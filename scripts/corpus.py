#!/usr/bin/env python3
"""Run fdcheck on the public corpus of the article (data/corpus/*.tsv) and summarise the result.

Usage:
    python3 -I scripts/corpus.py fetch DIR   # download the IFC files, run Syft on the images
    python3 -I scripts/corpus.py run DIR     # run fdcheck on DIR, print the summary as CSV

The files are not committed: the IFC samples come under their own licences and the SBOMs are
several megabytes each. `data/corpus/ifc.tsv` pins each IFC file by repository, commit and path,
`data/corpus/sbom.tsv` each image by its arm64 manifest digest, so that `fetch` gives back the
same inputs. `fetch` needs Syft (https://github.com/anchore/syft) for the images; `run` needs
only Python. Standard library only.
"""
import csv
import io
import json
import os
import subprocess
import sys
import urllib.parse
import urllib.request
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import fdcheck  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), "data", "corpus")


def rows(name):
    with open(os.path.join(DATA, name), newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def fetch(d):
    os.makedirs(d, exist_ok=True)
    for r in rows("ifc.tsv"):
        out = os.path.join(d, r["id"] + ".ifc")
        if not os.path.exists(out):
            url = "https://raw.githubusercontent.com/%s/%s/%s" % (
                r["repo"], r["commit"], urllib.parse.quote(r["path"]))
            with urllib.request.urlopen(url) as resp, open(out, "wb") as f:
                f.write(resp.read())
    for r in rows("sbom.tsv"):
        base = os.path.join(d, r["id"])
        if not os.path.exists(base + ".cdx.json"):
            subprocess.run(["syft", "-q", "registry:docker.io/library/%s@%s" % (
                r["image"].split(":")[0], r["digest"]),
                "-o", "spdx-json=%s.spdx.json" % base, "-o", "cyclonedx-json=%s.cdx.json" % base],
                check=True)


def report(argv):
    out = io.StringIO()
    with redirect_stdout(out):
        code = fdcheck.main(argv + ["--json"])
    return code, json.loads(out.getvalue())


def run(d):
    w = csv.writer(sys.stdout)
    w.writerow(["id", "kind", "source", "size", "failed checks", "findings"])
    for r in rows("ifc.tsv"):
        p = os.path.join(d, r["id"] + ".ifc")
        try:
            code, rep = report([p])
        except SystemExit as e:
            w.writerow([r["id"], "ifc", r["path"].split("/")[-1], "", "unread", str(e)])
            continue
        i = rep["info"]
        fails = [c for c in rep["checks"] if not c["ok"]]
        w.writerow([r["id"], "ifc", r["path"].split("/")[-1],
                    "%d bars (%d with a profile set), %d materials" % (
                        i["bars"], i["bars_with_profile_set"], i["materials"]),
                    "; ".join(c["check"] for c in fails),
                    "; ".join(str(len(c["findings"])) for c in fails)])
    for r in rows("sbom.tsv"):
        base = os.path.join(d, r["id"])
        code, rep = report([base + ".spdx.json", base + ".cdx.json"])
        fails = [c for c in rep["checks"] if not c["ok"]]
        i = rep["info"]
        w.writerow([r["id"], "sbom", r["image"], "%d / %d packages, %d / %d edges" % (
            i["spdx_packages"], i["cyclonedx_components"], i["spdx_edges"], i["cyclonedx_edges"]),
            "; ".join(c["check"] for c in fails),
                    "; ".join(str(len(c["findings"])) for c in fails)])


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("fetch", "run"):
        raise SystemExit(__doc__)
    {"fetch": fetch, "run": run}[sys.argv[1]](sys.argv[2])
