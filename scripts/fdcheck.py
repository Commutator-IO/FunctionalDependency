#!/usr/bin/env python3
"""Run the article's checks on real files, without Lean (issue #14).

Usage:
    python3 -I scripts/fdcheck.py MODEL.ifc
    python3 -I scripts/fdcheck.py DOC.spdx.json DOC.cdx.json
    python3 -I scripts/fdcheck.py TABLE.csv --key COL[,COL...] --value COL[,COL...]
    add --json for a machine-readable report.

Each check is the hypothesis of a theorem of this repository: when it passes, the translation it
guards loses nothing; when it fails, no correct translation exists. The report names, for each
check, that theorem and its file and line at the commit `PIN` below. The exit code is 0 when every
check passes and 1 otherwise, so that the tool can gate a pipeline.

The tool is outside the proofs, as the parsing scripts are: it reads the files with
`scripts/ifc_to_lean.py` and `scripts/sbom_to_lean.py`, and its own code is not verified. The
Lean files prove that the checks are the right ones, not that this script runs them correctly;
CI compares its dependency check with the one proved in Lean (`scripts/CompareFdcheck.lean`).
Standard library only.
"""
import argparse
import csv
import json
import os
import re
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import ifc_to_lean  # noqa: E402
import sbom_to_lean  # noqa: E402

REPO = "https://github.com/Commutator-IO/FunctionalDependency"
PIN = "6481dda2ed89a0505b824f6793a40d7bfbaed3cd"

# Theorem name -> (file, line) at PIN; `tests/test_fdcheck.py` checks each line against git.
THEOREMS = {
    "exists_normalization_iff": ("FunctionalDependency/Basic.lean", 66),
    "BimModel.exists_tables_iff": ("FunctionalDependency/Eurocode/Basic.lean", 122),
    "RealIfc.body_profile_eq": ("FunctionalDependency/Eurocode/RealIfc.lean", 154),
    "RealIfc.incomplete_profiles": ("FunctionalDependency/Eurocode/RealIfc.lean", 190),
    "RealIfc.no_yield_strength": ("FunctionalDependency/Eurocode/RealIfc.lean", 218),
    "SpdxDoc.exists_componentTable_iff": ("FunctionalDependency/SBOM/Basic.lean", 120),
    "RealDocs.Nginx.purlSet_spdx_eq": ("FunctionalDependency/SBOM/RealDocs.lean", 294),
    "RealDocs.Nginx.edgeSet_eq": ("FunctionalDependency/SBOM/RealDocs.lean", 306),
    "Process.mass_balanced_of_balanced": ("FunctionalDependency/Process/Alkylation.lean", 100),
}


def link(thm):
    path, line = THEOREMS[thm]
    return "%s/blob/%s/%s#L%d" % (REPO, PIN, path, line)


class Report:
    def __init__(self):
        self.checks = []
        self.info = {}

    def add(self, name, theorem, findings, note=None):
        """`findings` is a list of dicts, one per offending key or row; empty means pass."""
        self.checks.append({"check": name, "ok": not findings, "theorem": theorem,
                            "link": link(theorem), "findings": findings, "note": note})

    @property
    def ok(self):
        return all(c["ok"] for c in self.checks)

    def text(self):
        out = ["%s: %s" % kv for kv in self.info.items()]
        for c in self.checks:
            out.append("%s  %s" % ("PASS" if c["ok"] else "FAIL", c["check"]))
            out.append("      %s  %s" % (c["theorem"], c["link"]))
            if c["note"]:
                out.append("      " + c["note"])
            for f in c["findings"][:20]:
                out.append("      - " + json.dumps(f, ensure_ascii=False, default=str))
            if len(c["findings"]) > 20:
                out.append("      ... %d more (use --json)" % (len(c["findings"]) - 20))
        n = sum(not c["ok"] for c in self.checks)
        out.append("%d check(s), %d failed" % (len(self.checks), n))
        return "\n".join(out)


def fd_violations(rows, key, value):
    """The core check. `rows` is a list of (row id, record); `key` and `value` map a record to a
    hashable tuple. Returns one finding per key with more than one value, listing every row."""
    seen = {}
    for rid, r in rows:
        seen.setdefault(key(r), {}).setdefault(value(r), []).append(rid)
    return [{"key": k, "values": [{"value": v, "rows": ids} for v, ids in vs.items()]}
            for k, vs in seen.items() if len(vs) > 1]


# --- generic table -------------------------------------------------------------------------

def check_csv(path, keys, values, rep):
    with open(path, newline="", encoding="utf-8") as f:
        rd = csv.DictReader(f)
        missing = [c for c in keys + values if c not in (rd.fieldnames or [])]
        if missing:
            raise SystemExit("columns not in %s: %s" % (path, ", ".join(missing)))
        rows = [(i + 2, r) for i, r in enumerate(rd)]  # line numbers, header is line 1
    rep.add("%s -> %s" % (",".join(keys), ",".join(values)), "exists_normalization_iff",
            fd_violations(rows, lambda r: tuple(r[c] for c in keys),
                          lambda r: tuple(r[c] for c in values)),
            "rows are line numbers of %s" % path)


def parse_formula(text):
    """`C4H10` -> {"C": 4, "H": 10}; an element may repeat, as in `CH3CH2OH`."""
    if not re.fullmatch(r"(?:[A-Z][a-z]?\d*)+", text):
        raise SystemExit("not a molecular formula: %r" % text)
    out = {}
    for el, n in re.findall(r"([A-Z][a-z]?)(\d*)", text):
        out[el] = out.get(el, 0) + (int(n) if n else 1)
    return out


def check_balance(path, coef, formula_col, rep):
    with open(path, newline="", encoding="utf-8") as f:
        rd = csv.DictReader(f)
        missing = [c for c in (coef, formula_col) if c not in (rd.fieldnames or [])]
        if missing:
            raise SystemExit("columns not in %s: %s" % (path, ", ".join(missing)))
        rows = [(i + 2, r) for i, r in enumerate(rd)]
    total = {}
    for _, r in rows:
        nu = Fraction(r[coef] or "0")
        for el, n in parse_formula(r[formula_col]).items():
            total[el] = total.get(el, 0) + nu * n
    rep.info.update(elements=sorted(total))
    rep.add("every element balances (sum of %s x atoms = 0)" % coef,
            "Process.mass_balanced_of_balanced",
            [{"element": el, "net": str(v)} for el, v in sorted(total.items()) if v != 0],
            "when every element balances, mass balances too, whatever the atomic masses")


# --- IFC ------------------------------------------------------------------------------------

def micrometres(dims):
    """Dimensions rounded to the micrometre, so that 29999.9999999997 and 30000 agree."""
    return tuple(None if x is None else int(round(x)) for x in dims)


def check_ifc(path, rep):
    issues = []
    schema, materials, profiles, mprofs, bars, _ = ifc_to_lean.read_model(path, issues)
    # Bars with a single material profile, then the bars the strict reader leaves out: their
    # profile is the one their geometry sweeps, their material a directly associated IfcMaterial.
    rows = []
    for gid, _typ, name, _d, mp, body in bars:
        m, p = mprofs[mp]
        rows.append((gid or name, {"m": m, "p": p, "body": body, "set": True}))
    loose = [i for i in issues if i["kind"] == "bar without profile"]
    for i in loose:
        rows.append((i["element"], {"m": i["material"], "p": i["body"], "body": i["body"],
                                    "set": False, "association": i["association"]}))
    rep.info.update(schema=schema, bars=len(rows), bars_with_profile_set=len(bars),
                    bars_without_swept_body=sum(r["body"] is None for _, r in rows),
                    materials=len(materials), profiles=len(profiles),
                    other_elements_left_out=sum(i["kind"] != "unread outline" for i in issues)
                    - len(loose),
                    unread_outlines=sum(i["kind"] == "unread outline" for i in issues))
    rep.add("every bar has a profile and a material", "BimModel.exists_tables_iff",
            [{"bar": rid, "profile": None if r["p"] is None else profiles[r["p"]][1],
              "material": None if r["m"] is None else materials[r["m"]][0],
              "association": r.get("association")}
             for rid, r in rows if r["p"] is None or r["m"] is None],
            "a bar without either has no key for the section or the material table; the other "
            "checks run on the bars that have it. A bar without a profile set takes the profile "
            "its geometry sweeps")
    rep.add("profiles used by bars are named", "BimModel.exists_tables_iff",
            [{"bar": rid, "entity": profiles[r["p"]][0]}
             for rid, r in rows if r["p"] is not None and not profiles[r["p"]][1]],
            "an unnamed profile gives no key for the section table; it is left out of the "
            "profile-name check")
    withp = [(rid, r) for rid, r in rows if r["p"] is not None and profiles[r["p"]][1]]
    withm = [(rid, r) for rid, r in rows if r["m"] is not None]
    rep.add("profile name -> section (entity, dimensions, area)", "BimModel.exists_tables_iff",
            fd_violations(withp, lambda r: profiles[r["p"]][1],
                          lambda r: (profiles[r["p"]][0], micrometres(profiles[r["p"]][2]),
                                     profiles[r["p"]][3])),
            "rows are bar GlobalIds; dimensions compared to the micrometre")
    rep.add("material name -> material properties", "BimModel.exists_tables_iff",
            fd_violations(withm, lambda r: materials[r["m"]][0],
                          lambda r: (materials[r["m"]][1], tuple(materials[r["m"]][2]))),
            "rows are bar GlobalIds")
    rep.add("every bar's body is swept from its material profile", "RealIfc.body_profile_eq",
            [{"bar": rid, "material_profile": profiles[r["p"]][1],
              "body": None if r["body"] is None else profiles[r["body"]][1]}
             for rid, r in rows if r["set"] and r["body"] is not None and r["body"] != r["p"]],
            "a bar whose geometry is not a swept solid is counted in `bars_without_swept_body`")
    used = {}
    for rid, r in withp:
        used.setdefault(r["p"], []).append(rid)
    rep.add("profiles used by bars have every dimension", "RealIfc.incomplete_profiles",
            [{"profile": profiles[p][1], "entity": profiles[p][0],
              "missing_dimensions": [k for k, x in enumerate(profiles[p][2]) if x is None],
              "bars": ids}
             for p, ids in sorted(used.items()) if None in profiles[p][2]],
            "a missing dimension is `$` inside the list or a non-numeric token such as `nan.`")
    rep.add("materials used by bars state a strength", "RealIfc.no_yield_strength",
            [{"material": materials[m][0], "properties": [n for n, _ in materials[m][2]]}
             for m in sorted({r["m"] for _, r in withm})
             if not any("strength" in n.lower() for n, _ in materials[m][2])],
            "looked for a material property whose name contains 'strength'")
    return schema


# --- SBOM -----------------------------------------------------------------------------------

def check_sbom(spdx_path, cdx_path, rep):
    with open(spdx_path, encoding="utf-8") as f:
        s = json.load(f)
    left_out = []
    spdx_pkgs, cdx_pkgs, spdx_edges, cdx_edges, _ = sbom_to_lean.read(spdx_path, cdx_path,
                                                                      left_out)
    rep.info.update(spdx_packages=len(spdx_pkgs), cyclonedx_components=len(cdx_pkgs),
                    spdx_edges=len(set(spdx_edges)), cyclonedx_edges=len(set(cdx_edges)),
                    edges_left_out=len(left_out))
    supplier = {}
    for p in s["packages"]:
        u = sbom_to_lean.spdx_purl(p)
        if u is not None:
            supplier.setdefault(u, set()).add(p.get("supplier"))
    for label, pkgs, path in (("SPDX", spdx_pkgs, spdx_path), ("CycloneDX", cdx_pkgs, cdx_path)):
        rep.add("%s: package URL -> (name, version)" % label, "SpdxDoc.exists_componentTable_iff",
                fd_violations([(i, x) for i, x in enumerate(pkgs)], lambda x: x[0],
                              lambda x: x[1:]),
                "rows are positions in the package list of %s" % path)
    rep.add("SPDX: package URL -> supplier", "SpdxDoc.exists_componentTable_iff",
            [{"key": u, "suppliers": sorted(v - {None, "NOASSERTION"})}
             for u, v in sorted(supplier.items()) if len(v - {None, "NOASSERTION"}) > 1],
            "NOASSERTION and a missing supplier are read as unknown, not as a value")
    a, b = {x[0] for x in spdx_pkgs}, {x[0] for x in cdx_pkgs}
    rep.add("same package URLs in both documents", "RealDocs.Nginx.purlSet_spdx_eq",
            [{"only_in": "SPDX", "purl": u} for u in sorted(a - b)]
            + [{"only_in": "CycloneDX", "purl": u} for u in sorted(b - a)],
            "Syft and Trivy list the scanned image itself only in SPDX; the theorem proves it "
            "for nginx. Given two tools' documents, a package listed under two package URLs "
            "shows here twice")
    e1, e2 = set(spdx_edges), set(cdx_edges)
    rep.add("same dependency edges in both documents", "RealDocs.Nginx.edgeSet_eq",
            [{"only_in": "SPDX", "edge": e} for e in sorted(e1 - e2)]
            + [{"only_in": "CycloneDX", "edge": e} for e in sorted(e2 - e1)])


def kind(path):
    if path.lower().endswith(".ifc"):
        return "ifc"
    if path.lower().endswith(".csv"):
        return "csv"
    if path.lower().endswith(".json"):
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        if "spdxVersion" in d:
            return "spdx"
        if d.get("bomFormat") == "CycloneDX":
            return "cdx"
    raise SystemExit("unrecognised input %s (expected .ifc, .csv, SPDX or CycloneDX JSON; "
                     "manifests and lockfiles come with issue #12)" % path)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="+")
    ap.add_argument("--key", help="CSV: comma-separated key columns")
    ap.add_argument("--value", help="CSV: comma-separated value columns")
    ap.add_argument("--balance", metavar="COLUMN",
                    help="CSV: check that the reaction with these stoichiometric coefficients "
                    "balances every element of the formula column")
    ap.add_argument("--formula", default="formula", help="CSV: the formula column (default: "
                    "formula)")
    ap.add_argument("--json", action="store_true", help="print a JSON report")
    a = ap.parse_args(argv)
    kinds = [kind(p) for p in a.files]
    rep = Report()
    if kinds == ["ifc"]:
        check_ifc(a.files[0], rep)
    elif sorted(kinds) == ["cdx", "spdx"]:
        spdx = a.files[kinds.index("spdx")]
        cdx = a.files[kinds.index("cdx")]
        check_sbom(spdx, cdx, rep)
    elif kinds == ["csv"]:
        if not (a.key and a.value) and not a.balance:
            raise SystemExit("a CSV table needs --key and --value, or --balance")
        if a.key and a.value:
            check_csv(a.files[0], a.key.split(","), a.value.split(","), rep)
        if a.balance:
            check_balance(a.files[0], a.balance, a.formula, rep)
    else:
        raise SystemExit("expected one IFC file, one SPDX and one CycloneDX document, or one CSV "
                         "table; got %s" % ", ".join(kinds))
    if a.json:
        print(json.dumps({"ok": rep.ok, "pin": PIN, "info": rep.info, "checks": rep.checks},
                         indent=2,
                         ensure_ascii=False, default=str))
    else:
        print(rep.text())
    return 0 if rep.ok else 1


if __name__ == "__main__":
    sys.exit(main())
