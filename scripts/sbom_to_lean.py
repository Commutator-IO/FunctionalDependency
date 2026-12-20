#!/usr/bin/env python3
"""Write a Lean data module from an SPDX 2.3 JSON and a CycloneDX JSON SBOM (Syft output).

Usage:
    python3 -I scripts/sbom_to_lean.py NAME SPDX_JSON CDX_JSON OUT_LEAN [--line TEXT]...

NAME is the last component of the module, e.g. `Nginx` for `FunctionalDependency.SBOM.Data.Nginx`.
Each `--line` adds a line, verbatim, to the module docstring (the artefact, its digest, the
regeneration commands); an empty one starts a new paragraph.

The documents are read as `scripts/sbom_compare.py` reads them:

* the SPDX packages that carry a package URL (an `externalRefs` entry of type `purl`), with their
  `name` and `versionInfo`;
* the CycloneDX `components` that carry a `purl`, with their `name` and `version`;
* the SPDX `DEPENDENCY_OF` and `DEPENDS_ON` relationships between two packages, `A DEPENDENCY_OF
  B` read as the edge B -> A (B depends on A, Syft's form) and `A DEPENDS_ON B` as A -> B (Trivy's);
* the CycloneDX `dependencies`, `ref` -> each entry of `dependsOn`, the `bom-ref`s read as the
  package URLs of the components they name.

The module has one table `purls` of every package URL of either document, sorted by code point
and without repetition; the package lists and the edge lists refer to it by index. Packages and
edges are kept in document order, repetitions included, so that the Lean side does not depend on
any sorting done here. Fails if an edge has an end without a package URL. Standard library only.
"""
import argparse
import json
import textwrap


def spdx_purl(p):
    for r in p.get("externalRefs", []):
        if r.get("referenceType") == "purl":
            return r["referenceLocator"]
    return None


def lean_str(s):
    if s is None:
        raise SystemExit("missing string")
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append("\\x%02x" % ord(ch))
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def read(spdx_path, cdx_path, issues=None):
    """Read both documents. With `issues` (a list), an edge with an end without a package URL is
    recorded there and left out instead of failing; the Lean data are always read strictly."""
    with open(spdx_path, encoding="utf-8") as f:
        s = json.load(f)
    with open(cdx_path, encoding="utf-8") as f:
        c = json.load(f)
    byid = {p["SPDXID"]: p for p in s["packages"]}
    spdx_pkgs = [(spdx_purl(p), p.get("name"), p.get("versionInfo"))
                 for p in s["packages"] if spdx_purl(p) is not None]
    spdx_edges = []
    for r in s.get("relationships", []):
        t = r["relationshipType"]
        if (t in ("DEPENDENCY_OF", "DEPENDS_ON") and r["spdxElementId"] in byid
                and r["relatedSpdxElement"] in byid):
            # Syft writes B DEPENDENCY_OF A, Trivy A DEPENDS_ON B; both give the edge A -> B.
            x, y = spdx_purl(byid[r["spdxElementId"]]), spdx_purl(byid[r["relatedSpdxElement"]])
            e = (y, x) if t == "DEPENDENCY_OF" else (x, y)
            if None in e:
                if issues is None:
                    raise SystemExit("SPDX edge with an end without a package URL: %r" % (r,))
                issues.append(("SPDX", e))
                continue
            spdx_edges.append(e)
    comps = c.get("components", [])
    cdx_pkgs = [(x["purl"], x.get("name"), x.get("version")) for x in comps if x.get("purl")]
    ref = {x["bom-ref"]: x.get("purl") for x in comps if "bom-ref" in x}
    cdx_edges = []
    for d in c.get("dependencies", []) or []:
        for t in d.get("dependsOn", []) or []:
            e = (ref.get(d["ref"]), ref.get(t))
            if None in e:
                if issues is None:
                    raise SystemExit("CycloneDX edge with an end without a package URL: %r" % (e,))
                issues.append(("CycloneDX", e))
                continue
            cdx_edges.append(e)
    meta = {
        "spdxVersion": s.get("spdxVersion"),
        "cdxVersion": c.get("specVersion"),
        "creators": s.get("creationInfo", {}).get("creators", []),
        "created": s.get("creationInfo", {}).get("created", ""),
        "services": len(c.get("services", []) or []),
    }
    return spdx_pkgs, cdx_pkgs, spdx_edges, cdx_edges, meta


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("spdx")
    ap.add_argument("cdx")
    ap.add_argument("out")
    ap.add_argument("--line", action="append", default=[])
    ap.add_argument("--skip-unkeyed", action="store_true",
                    help="leave out, and count, the edges with an end without a package URL")
    a = ap.parse_args()
    left_out = [] if a.skip_unkeyed else None
    spdx_pkgs, cdx_pkgs, spdx_edges, cdx_edges, meta = read(a.spdx, a.cdx, left_out)
    purls = sorted({p for p, _, _ in spdx_pkgs} | {p for p, _, _ in cdx_pkgs})
    ix = {p: i for i, p in enumerate(purls)}
    tool = ", ".join(meta["creators"])
    w = []

    def para(text):
        return textwrap.fill(text, width=100, break_long_words=False, break_on_hyphens=False)

    w.append("/-\nCopyright (c) 2026 Michel Hua. All rights reserved.\n"
             "Released under Apache 2.0 license as described in the file LICENSE.\n"
             "Authors: Michel Hua\n-/\nmodule\n\npublic import Mathlib\n\n")
    w.append("/-!\n# SBOM data: %s\n\n" % a.name)
    w.append(para("Generated by `scripts/sbom_to_lean.py`; do not edit by hand. Package URLs are kept "
                  "whole, one per line, hence no line-length linter after this docstring.") + "\n\n")
    w.append(para("Source: %s (%s) and CycloneDX %s, created %s by %s; %d CycloneDX services."
                  % (meta["spdxVersion"], a.spdx.rsplit("/", 1)[-1], meta["cdxVersion"],
                     meta["created"], tool, meta["services"])) + "\n\n")
    for line in a.line:
        if len(line) > 100:
            raise SystemExit("--line longer than 100 characters: %r" % line)
    w.append("".join(line + "\n" for line in a.line) + "\n")
    w.append(para("Counts as generated: %d package URLs in all; SPDX %d packages with a package "
                  "URL, %d dependency edges; CycloneDX %d components with a package URL, %d "
                  "dependency edges." % (len(purls), len(spdx_pkgs), len(spdx_edges),
                                         len(cdx_pkgs), len(cdx_edges)))
             + ("" if not left_out else "\n\n" + para(
                 "Left out: %d SPDX and %d CycloneDX edges with an end without a package URL."
                 % (sum(1 for d, _ in left_out if d == "SPDX"),
                    sum(1 for d, _ in left_out if d == "CycloneDX"))))
             + "\n-/\n\n")
    w.append("set_option linter.style.longLine false\n\n")
    w.append("@[expose] public section\n\nnamespace FunctionalDependency.SBOM.Data.%s\n" % a.name)

    def pkg_list(doc, ident, pkgs):
        w.append("\nset_option maxRecDepth 10000 in")
        w.append("\n/-- The %s packages with a package URL, in document order: index of the\n"
                 "URL in `purls`, name, version (empty where the document gives none). -/\n" % doc)
        w.append("def %sPkgs : List (ℕ × String × String) := [\n" % ident)
        w.append(",\n".join("  (%d, %s, %s)" % (ix[p], lean_str(n), lean_str(v or ""))
                            for p, n, v in pkgs))
        w.append("]\n")

    def edge_list(doc, ident, edges):
        w.append("\nset_option maxRecDepth 10000 in")
        w.append("\n/-- The %s dependency edges, in document order: `(i, j)` when the package\n"
                 "of URL `purls[i]` depends on the package of URL `purls[j]`. -/\n" % doc)
        w.append("def %sEdges : List (ℕ × ℕ) := [\n" % ident)
        lines = []
        row = []
        for x, y in edges:
            row.append("(%d, %d)" % (ix[x], ix[y]))
            if len(row) == 8:
                lines.append("  " + ", ".join(row))
                row = []
        if row:
            lines.append("  " + ", ".join(row))
        w.append(",\n".join(lines))
        w.append("]\n")

    w.append("\nset_option maxRecDepth 10000 in")
    w.append("\n/-- Every package URL of either document, sorted by code point, without "
             "repetition. -/\n")
    w.append("def purls : List String := [\n")
    w.append(",\n".join("  " + lean_str(p) for p in purls))
    w.append("]\n")
    pkg_list("SPDX", "spdx", spdx_pkgs)
    pkg_list("CycloneDX", "cdx", cdx_pkgs)
    edge_list("SPDX", "spdx", spdx_edges)
    edge_list("CycloneDX", "cdx", cdx_edges)
    w.append("\nend FunctionalDependency.SBOM.Data.%s\n" % a.name)
    with open(a.out, "w", encoding="utf-8") as f:
        f.write("".join(w))
    print(a.name, "purls", len(purls), "SPDX pkgs", len(spdx_pkgs), "edges", len(spdx_edges),
          "distinct", len(set(spdx_edges)), "| CycloneDX pkgs", len(cdx_pkgs), "edges",
          len(cdx_edges), "distinct", len(set(cdx_edges)))
    only_s = sorted({p for p, _, _ in spdx_pkgs} - {p for p, _, _ in cdx_pkgs})
    only_c = sorted({p for p, _, _ in cdx_pkgs} - {p for p, _, _ in spdx_pkgs})
    print("only SPDX:", [(ix[p], p) for p in only_s],
          "only CycloneDX:", [(ix[p], p) for p in only_c])


if __name__ == "__main__":
    main()
