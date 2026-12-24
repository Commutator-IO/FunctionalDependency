# FunctionalDependency

When can a table be split in two without losing or inventing data? Exactly when a functional
dependency holds. This repository proves that in Lean 4, for every table, and applies it to
structural engineering, software bills of materials and a refinery stream. It depends on
[Mathlib](https://github.com/leanprover-community/mathlib4) and on
[lean-pool](https://github.com/LeanPool/lean-pool/tree/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies), project `RelationalDependencies`, which holds the general theory, first written
here.

## The idea

In a table, the functional dependency `X → Y` holds when two rows with the same `X` have the
same `Y`: `Y` is a function of `X`. Take a flat table `parts(part, material, density)`. Splitting
it into `parts(part, material_id)` and `materials(id, density)` loses nothing exactly when each
material has a single density, `material → density`. This is the basis of the normal forms of
relational databases.

- **For a data engineer**: the split is always reversible by a join when the dependency holds;
  when it fails, the join adds rows that were never in the table.
- **For a structural engineer**: an IFC model converts to an analysis model with a section table
  and a material table only if two members of the same grade have the same yield strength and
  two members of the same profile have the same area. If one S355 beam says 355 MPa and another
  345, the conversion must be refused, not rounded silently. Once the condition holds, the
  Eurocode check gives the same verdict on both models.
- **For software supply chains**: SPDX and CycloneDX describe the same artefact; the package URL
  must determine name, version and supplier for a component table to exist, and the proofs list
  what each format loses.

## The general theorem

The general theory is in lean-pool at commit `091ca87`, project
[`RelationalDependencies`](https://github.com/LeanPool/lean-pool/tree/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies) (namespace `LeanPool.RelationalDependencies`), a Lake dependency;
only its modules are built, not the rest of lean-pool. This repository keeps what lean-pool does
not have: `FunctionalDependency/Basic.lean` (Heath's and Fagin's theorems on three attributes, and
`exists_normalization_iff`, the form of the normalisation theorem that the applications use),
`Update.lean` and `Examples.lean` (the steel members, the sample house of the corpus).

| Statement | Lean | File |
|---|---|---|
| A separate table keyed injectively by `X`, with every entry used, exists iff `X → Y` | `exists_normalization_iff_holds`; here `exists_normalization_iff` | [Basic](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Basic.lean); `Basic` |
| That table is unique up to a unique bijection | `exists_equiv_range` | [Basic](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Basic.lean) |
| `X → Y` iff `Y` is a function of `X` (Mathlib's `Function.FactorsThrough`) | `holds_iff_exists_comp`, `holds_iff_factorsThrough` | [Basic](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Basic.lean) |
| Heath (1971): if `A → B`, a relation on `A, B, C` is the join of its projections on `A, B` and `A, C` | `join_proj_eq_of_fd` | `Basic` |
| Without the dependency the join can add rows | `exists_join_proj_ne` | `Basic` |
| The dependency is sufficient, not necessary, for a lossless join | `join_proj_univ`, `not_fd_univ` | `Basic` |
| Fagin (1977): a relation is the join of its projections iff the multivalued dependency `A ↠ B` holds | `join_proj_eq_iff_mvd`, `mvd_of_fd` | `Basic` |
| Armstrong (1974): reflexivity, augmentation and transitivity derive exactly the dependencies that hold in every relation satisfying the given ones | `derives_iff_sat`, `sat_of_derives`, `derives_of_sat` | [Armstrong](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Armstrong.lean) |
| `X → Y` is derived iff `Y` lies in the closure of `X` | `derives_iff_subset_closure` | [Armstrong](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Armstrong.lean) |
| The closure algorithm is correct, so implication between dependencies and superkeys are decidable | `mem_attrClosure_iff`, `derives_iff_subset_attrClosure`, `isSuperkey_iff` | [Closure](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Closure.lean) |
| Boyce–Codd: splitting along violations stops, gives parts in normal form that cover the schema, and loses nothing | `decompose`, `bcnf_of_mem_decompose`, `exists_mem_decompose`, `lossless_decompose` | [BoyceCodd](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/BoyceCodd.lean) |
| Beeri, Fagin and Howard's rules derive exactly the functional and multivalued dependencies that hold in every relation satisfying the given ones | `satisfies_of_entails`, `entails_of_satisfies`, `entails_iff_satisfies` | [Multivalued](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Multivalued.lean) |
| The flat table of steel members splits into sections, materials and bars, all in normal form, and loses nothing | `Eurocode.violates_profile`, `bcnf_bars`, `BimModel.lossless_tables` | `Eurocode/FlatTable` |
| Sorting by key and comparing neighbours gives the same answer as comparing every pair | `checkFast_eq_check` | [FastCheck](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/FastCheck.lean) |
| The least number of rows to remove so that `X → Y` holds | `defect_isLeast`, `defect_eq_zero_iff` | [Approximate](https://github.com/LeanPool/lean-pool/blob/091ca8721dc31a5f823b5b33af8b6d26095d67ea/LeanPool/RelationalDependencies/Approximate.lean) |
| Updating the separate table keeps the dependency; updating one flat row breaks it when another row has the same key | `holds_update_entry`, `not_holds_update_row` | `Update` |

## How the files fit together

An arrow from `A` to `B` means that `B` imports `A`; imports already implied by another path are left
out. Cylinders are data files written by the scripts from real documents; the modules of the
`lean-pool` box are those of lean-pool's `RelationalDependencies`, the others are in this repository.
The three applications rest on `Basic`; only `Eurocode/FlatTable.lean` also needs the theory of several
dependencies. `Nginx2Root` and `Lock` stand alone: they use Mathlib only.

```mermaid
flowchart TD
  subgraph PoolG["lean-pool: RelationalDependencies"]
    LP_Basic["Basic<br>normalisation, check"]
    FastCheck["FastCheck<br>check by sorting"]
    Approximate["Approximate<br>rows to repair"]
    Armstrong["Armstrong<br>the three rules"]
    Closure["Closure<br>closure algorithm, keys"]
    BoyceCodd["BoyceCodd<br>splitting to normal form"]
    Multivalued["Multivalued<br>Beeri, Fagin, Howard"]
  end
  subgraph TheoryG["Kept here"]
    Basic["Basic<br>Heath, Fagin"]
    Update["Update<br>correcting a value"]
    Examples["Examples<br>steel members"]
  end
  subgraph SteelG["Eurocode: steel"]
    Eurocode_Basic["Basic<br>BIM and analysis models"]
    Eurocode_Steel["Steel<br>cross-section checks"]
    Eurocode_PortalFrame["PortalFrame<br>IPE 300, S355"]
    Eurocode_FlatTable["FlatTable<br>why three tables"]
    Eurocode_RealIfc["RealIfc<br>a public IFC file"]
    Eurocode_Data_RfemDemo[("Data.RfemDemo")]
  end
  subgraph RefineryG["Process: refinery"]
    Process_Alkylation["Alkylation<br>balances, isomers, kinetics"]
  end
  subgraph SoftwareG["SBOM: software"]
    SBOM_Basic["Basic<br>SPDX and CycloneDX"]
    SBOM_Vex["Vex<br>vulnerability statements"]
    SBOM_VexBridge["VexBridge<br>VEX between formats"]
    SBOM_Nginx2Root["Nginx2Root<br>an nginx advisory"]
    SBOM_Requests["Requests<br>the requests package"]
    SBOM_RealDocs["RealDocs<br>Syft documents"]
    SBOM_ToolPair["ToolPair<br>Trivy against Syft"]
    SBOM_Lock["Lock<br>manifest, lockfile, SBOM"]
    SBOM_Data_Requests[("Data.Requests")]
    SBOM_Data_Nginx[("Data.Nginx")]
    SBOM_Data_NginxTrivy[("Data.NginxTrivy")]
  end
  LP_Basic --> Basic
  LP_Basic --> Update
  LP_Basic --> FastCheck
  LP_Basic --> Approximate
  Basic --> Eurocode_Basic
  Basic --> SBOM_Basic
  Basic --> Process_Alkylation
  Update --> Eurocode_FlatTable
  Armstrong --> Closure
  Armstrong --> Multivalued
  Closure --> BoyceCodd
  Closure --> Examples
  Approximate --> Examples
  BoyceCodd --> Eurocode_FlatTable
  Eurocode_Basic --> Eurocode_Steel
  Eurocode_Basic --> Eurocode_FlatTable
  Eurocode_Basic --> Eurocode_RealIfc
  Eurocode_Steel --> Eurocode_PortalFrame
  Eurocode_Data_RfemDemo --> Eurocode_RealIfc
  SBOM_Basic --> SBOM_Requests
  SBOM_Vex --> SBOM_VexBridge
  SBOM_Vex --> SBOM_Requests
  SBOM_Requests --> SBOM_RealDocs
  SBOM_RealDocs --> SBOM_ToolPair
  SBOM_Data_Requests --> SBOM_RealDocs
  SBOM_Data_Nginx --> SBOM_RealDocs
  SBOM_Data_NginxTrivy --> SBOM_ToolPair
```

## Applications

- `Eurocode/`: a BIM ↔ structural-analysis bridge, EN 1993-1-1 cross-section checks and a steel
  portal frame (see `docs/eurocode/README.md`). On a portal frame in IPE 300 S355, a column at
  1200 kN passes and at 2000 kN fails, in both models.
  - `Eurocode/Data/RfemDemo.lean`: the materials, profiles and bars of a public IFC4 file (the
    MIT-licensed RFEM 6 example `Mymodel.ifc` of Dlubal Software, pinned by commit and SHA-256),
    written by `scripts/ifc_to_lean.py`; the IFC file itself is not kept.
  - `Eurocode/RealIfc.lean`: on these data, checked by the kernel: the 39 bars as a `BimModel`,
    the profile name determines the area and the material name the Young modulus, so the
    analytical tables exist; the file gives no yield strength, and one profile has no number for
    two dimensions.
- `SBOM/`: an SPDX ↔ CycloneDX bridge for the software bills of materials of the EU Cyber
  Resilience Act.
  - `SBOM/Requests.lean`, `SBOM/Data/`, `SBOM/RealDocs.lean`: the SBOMs of `requests` 2.34.2 and
    of the nginx 1.27.3 image from Syft, written by `scripts/sbom_to_lean.py`; both formats list
    the same package URLs and dependency edges, checked by the kernel.
  - `SBOM/ToolPair.lean`: the same image read by Trivy 0.77.0 and compared with Syft: the
    package URL is not a shared key (32 of 149 agree as strings), the name and version are.
  - `SBOM/Vex.lean`, `SBOM/VexBridge.lean`: when a component proof applies to an SBOM entry, and
    what the translation of VEX statements between the formats loses.
  - `SBOM/Nginx2Root.lean`: what a bill of materials decides about CVE-2026-123007: version,
    HTTP/2 and patch status are all needed.
  - `SBOM/Lock.lean`: manifest, lockfile and SBOM as three views of a package. Semantic versions
    form a linear order and npm's `^` and `~` are intervals of it; a hash table keyed by (name,
    version) exists exactly when the lockfile's FD holds; every direct dependency found in the
    shipped artefact satisfies the manifest's constraint.
- `Process/Alkylation.lean`: a refinery stream. The alkylation `i-C₄H₁₀ + C₄H₈ → C₈H₁₈` balances
  every element, and an element balance gives the mass balance whatever the atomic masses; molar
  masses come from a table keyed by formula, but isobutane and n-butane share C₄H₁₀, so no
  formula-keyed table carries what tells them apart.

## Use it without Lean

`scripts/fdcheck.py` runs the checks on real files, with Python's standard library only, and
reports each offending key with its rows and the theorem that justifies the check (a link to the
file and line at a pinned commit). The exit code is 0 when every check passes and 1 otherwise;
`--json` gives a machine-readable report.

```
python3 -I scripts/fdcheck.py Mymodel.ifc
python3 -I scripts/fdcheck.py requests.spdx.json requests.cdx.json
python3 -I scripts/fdcheck.py sections.csv --key profile --value area
python3 -I scripts/fdcheck.py data/alkylation/feed.csv --balance nu --key formula --value component
```

`scripts/corpus.py fetch DIR` downloads 50 public IFC files and runs
[Syft](https://github.com/anchore/syft) on 20 container images, each pinned in `data/corpus/`;
`scripts/corpus.py run DIR` runs `fdcheck` on all of them. The files are not redistributed.

The tool is outside the proofs: the Lean files prove that the checks are the right ones (when
they pass the split loses nothing, when they fail no split is correct), not that the script runs
them correctly. CI compares the two: `scripts/fdcheck_cases.py` writes every table of at most four
rows on two keys and two values, 1,000 random CSV tables and the tables of the real files above,
with the answers of `fdcheck`, and `scripts/CompareFdcheck.lean` runs `check` and `checkFast`,
proved correct in Lean, on the same rows. Any disagreement, on the answer or on the offending keys,
fails the build. This tests the dependency check, not the parsing of IFC and SBOM files. Tests: `python3 -I -m unittest discover -s tests`, with `FDCHECK_IFC` set to the
IFC file for its test.

## Build

`lake build`, then `lake env lean --run scripts/CheckAxioms.lean FunctionalDependency
FunctionalDependency LeanPool.RelationalDependencies`, which fails if any theorem of this repository
or of the lean-pool project it imports depends on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`. The CI runs both. `lake build` fetches lean-pool and TauCeti, which lean-pool
requires, but builds only the modules of `RelationalDependencies` that are imported, with
Mathlib's compiled cache.

## Article

M. Hua, *Converting a bill of materials without loss: three engineering fields, checked in Lean*,
[hexagon:2612.07054](https://hexagonmath.org/2612.07054v1), December 2026. The source is
`docs/article/article.tex`, with a French version beside it.

## Related work

T. Paviot, V. Fortineau and S. Lamouri, *Toposes as Bridges for Verifying Semantic
Interoperability Across Lifecycle Bill-of-Materials Views*,
[arXiv:2612.25357](https://arxiv.org/abs/2612.25357), study the same part–material
normalisation with geometric theories and classifying toposes; their article is checked in Lean
in [PaviotBridgesProofs](https://github.com/Commutator-IO/PaviotBridgesProofs), where the
applications of this repository were first written. Nothing here depends on it.

## Licence

Apache 2.0.
