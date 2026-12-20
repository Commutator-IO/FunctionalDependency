#!/usr/bin/env python3
"""Compare an SPDX 2.3 JSON and a CycloneDX JSON SBOM of the same artefact (Syft output).

Usage: python3 -m venv venv && venv/bin/pip install requests==2.34.2
       syft dir:venv -o spdx-json=rq.spdx.json -o cyclonedx-json=rq.cdx.json
       python3 -I scripts/sbom_compare.py rq.spdx.json rq.cdx.json
or, for an image: syft registry:docker.io/library/nginx:1.27.3 -o spdx-json=... -o cyclonedx-json=...
"""
import collections
import json
import sys


def spdx_purl(p):
    for r in p.get("externalRefs", []):
        if r.get("referenceType") == "purl":
            return r["referenceLocator"]
    return None


def main(spdx_path, cdx_path):
    s = json.load(open(spdx_path))
    c = json.load(open(cdx_path))
    pk = s["packages"]
    byid = {p["SPDXID"]: p for p in pk}
    comps = c.get("components", [])
    print("SPDX", s.get("spdxVersion"), len(pk), "packages,", len(s.get("relationships", [])),
          "relationships", dict(collections.Counter(r["relationshipType"]
                                                    for r in s.get("relationships", []))))
    print("CycloneDX", c.get("specVersion"), len(comps), "components",
          dict(collections.Counter(x.get("type") for x in comps)),
          len(c.get("services", []) or []), "services")
    sp = {spdx_purl(p) for p in pk} - {None}
    cp = {x.get("purl") for x in comps} - {None}
    print("distinct purls: SPDX", len(sp), "CycloneDX", len(cp), "common", len(sp & cp))
    print("only SPDX:", sorted(sp - cp))
    print("only CycloneDX:", sorted(cp - sp))
    e1 = {(spdx_purl(byid[r["relatedSpdxElement"]]), spdx_purl(byid[r["spdxElementId"]]))
          for r in s.get("relationships", [])
          if r["relationshipType"] == "DEPENDENCY_OF"
          and r["spdxElementId"] in byid and r["relatedSpdxElement"] in byid}
    ref = {x["bom-ref"]: x.get("purl") for x in comps if "bom-ref" in x}
    e2 = {(ref.get(d["ref"]), ref.get(t)) for d in c.get("dependencies", [])
          for t in d.get("dependsOn", [])}
    print("dependency edges: SPDX", len(e1), "CycloneDX", len(e2), "equal:", e1 == e2)
    groups = collections.defaultdict(set)
    for p in pk:
        groups[spdx_purl(p)].add((p.get("name"), p.get("versionInfo"), p.get("supplier")))
    bad = {u: v for u, v in groups.items() if u and len(v) > 1}
    print("strict FD purl -> (name, version, supplier) violations:", len(bad))
    weak = all(len({(n, v) for n, v, _ in t}) == 1
               and len({su for *_, su in t if su != "NOASSERTION"}) <= 1 for t in bad.values())
    print("weak FD (NOASSERTION as unknown) holds:", weak)
    for u, v in sorted(bad.items()):
        print(" ", u, sorted(v, key=str))


if __name__ == "__main__":
    main(*sys.argv[1:3])
