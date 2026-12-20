"""Tests of scripts/fdcheck.py. Run: python3 -I -m unittest discover -s tests

The IFC test needs Dlubal's `Mymodel.ifc` (see FunctionalDependency/Eurocode/Data/RfemDemo.lean for
its source and SHA-256); set FDCHECK_IFC to its path, otherwise it is skipped.
"""
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from decimal import Decimal

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import fdcheck  # noqa: E402

SPDX = os.path.join(ROOT, "data/sbom/requests-2.34.2.spdx.json")
CDX = os.path.join(ROOT, "data/sbom/requests-2.34.2.cdx.json")


def run(*argv):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = fdcheck.main([*argv, "--json"])
    return code, json.loads(out.getvalue())


def failed(report):
    return {c["check"]: c["findings"] for c in report["checks"] if not c["ok"]}


class TheoremLinks(unittest.TestCase):
    def test_lines_at_pin(self):
        for thm, (path, line) in fdcheck.THEOREMS.items():
            src = subprocess.run(["git", "-C", ROOT, "show", "%s:%s" % (fdcheck.PIN, path)],
                                 capture_output=True, text=True, check=True).stdout
            text = src.split("\n")[line - 1]
            self.assertTrue(text.startswith("theorem " + thm.split(".")[-1] + " ")
                            or text.startswith("theorem " + thm.split(".", 1)[-1] + " ")
                            or ("theorem " + ".".join(thm.split(".")[-2:]) + " ") in text,
                            "%s not at %s:%d: %r" % (thm, path, line, text))


class Core(unittest.TestCase):
    def test_fd_violations(self):
        rows = [(1, ("a", 1)), (2, ("a", 1)), (3, ("b", 2)), (4, ("b", 3))]
        v = fdcheck.fd_violations(rows, lambda r: r[0], lambda r: r[1])
        self.assertEqual(v, [{"key": "b", "values": [{"value": 2, "rows": [3]},
                                                     {"value": 3, "rows": [4]}]}])

    def test_csv(self):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "t.csv")
            with open(p, "w") as f:
                f.write("profile,area\nIPE 200,2850\nIPE 200,2850\nHEB 200,7808\nHEB 200,7810\n")
            code, rep = run(p, "--key", "profile", "--value", "area")
            self.assertEqual(code, 1)
            (findings,) = failed(rep).values()
            self.assertEqual(findings[0]["key"], ["HEB 200"])
            self.assertEqual([x["rows"] for x in findings[0]["values"]], [[4], [5]])


class Sbom(unittest.TestCase):
    def test_requests_passes(self):
        code, rep = run(SPDX, CDX)
        self.assertEqual((code, failed(rep)), (0, {}))
        code2, _ = run(CDX, SPDX)  # order does not matter
        self.assertEqual(code2, 0)

    def test_tampered_documents_fail(self):
        with open(SPDX) as f:
            s = json.load(f)
        with open(CDX) as f:
            c = json.load(f)
        pkg = next(p for p in s["packages"] if fdcheck.sbom_to_lean.spdx_purl(p))
        dup = dict(pkg, SPDXID="SPDXRef-dup", versionInfo="0.0.0-other")
        s["packages"].append(dup)
        gone = next(x for x in c["components"] if x.get("purl"))
        removed = gone["purl"]
        c["components"] = [x for x in c["components"] if x is not gone]
        ref = gone.get("bom-ref")
        c["dependencies"] = [dict(d, dependsOn=[t for t in d.get("dependsOn", []) if t != ref])
                             for d in c.get("dependencies", []) if d["ref"] != ref]
        with tempfile.TemporaryDirectory() as d:
            ps, pc = os.path.join(d, "s.json"), os.path.join(d, "c.json")
            for path, doc in ((ps, s), (pc, c)):
                with open(path, "w") as f:
                    json.dump(doc, f)
            code, rep = run(ps, pc)
        self.assertEqual(code, 1)
        f = failed(rep)
        self.assertIn("SPDX: package URL -> (name, version)", f)
        self.assertIn({"only_in": "SPDX", "purl": removed},
                      f["same package URLs in both documents"])


@unittest.skipUnless(os.environ.get("FDCHECK_IFC"), "set FDCHECK_IFC to Mymodel.ifc")
class Ifc(unittest.TestCase):
    def test_mymodel(self):
        code, rep = run(os.environ["FDCHECK_IFC"])
        self.assertEqual(code, 1)
        f = failed(rep)
        self.assertEqual((rep["info"]["bars"], rep["info"]["bars_with_profile_set"]), (39, 39))
        self.assertEqual(set(f), {"profiles used by bars have every dimension",
                                  "materials used by bars state a strength"})
        (uu,) = f["profiles used by bars have every dimension"]
        self.assertEqual((uu["profile"], uu["missing_dimensions"], len(uu["bars"])),
                         ("UU 150/75/125/8/6/12/0/0", [1, 3], 1))
        self.assertEqual(len(f["materials used by bars state a strength"]), 4)


if __name__ == "__main__":
    unittest.main()


class Corpus(unittest.TestCase):
    def test_manifests(self):
        import corpus
        ifc, sbom = corpus.rows("ifc.tsv"), corpus.rows("sbom.tsv")
        self.assertEqual((len(ifc), len(sbom)), (50, 20))
        ids = [r["id"] for r in ifc + sbom]
        self.assertEqual(len(ids), len(set(ids)))
        for r in ifc:
            self.assertRegex(r["commit"], "^[0-9a-f]{40}$")
        for r in sbom:
            self.assertRegex(r["digest"], "^sha256:[0-9a-f]{64}$")

    def test_micrometres(self):
        self.assertEqual(fdcheck.micrometres([Decimal("29999.9999999997"), None, 30000]),
                         (30000, None, 30000))


class Balance(unittest.TestCase):
    FEED = os.path.join(ROOT, "data", "alkylation", "feed.csv")

    def test_parse_formula(self):
        self.assertEqual(fdcheck.parse_formula("C8H18"), {"C": 8, "H": 18})
        self.assertEqual(fdcheck.parse_formula("CH3CH2OH"), {"C": 2, "H": 6, "O": 1})

    def test_alkylation(self):
        code, rep = run(self.FEED, "--balance", "nu", "--key", "formula", "--value", "component")
        self.assertEqual(code, 1)
        ok = {c["check"]: c["ok"] for c in rep["checks"]}
        self.assertEqual(ok, {"formula -> component": False,
                              "every element balances (sum of nu x atoms = 0)": True})

    def test_unbalanced(self):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "r.csv")
            with open(self.FEED, encoding="utf-8") as f, open(p, "w", encoding="utf-8") as g:
                g.write(f.read().replace("C8H18", "C8H16"))
            code, rep = run(p, "--balance", "nu")
        self.assertEqual(code, 1)
        self.assertEqual(rep["checks"][0]["findings"], [{"element": "H", "net": "-2"}])
