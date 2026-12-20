/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.SBOM.RealDocs
public import FunctionalDependency.SBOM.Data.NginxTrivy

/-!
# Two tools on one image: Trivy against Syft

`Data/Nginx.lean` holds the SPDX and CycloneDX documents Syft 1.58.0 writes for the image
`nginx:1.27.3` (arm64), `Data/NginxTrivy.lean` those Trivy 0.77.0 writes for the same manifest.
Every fact below is checked by the kernel on these lists.

Each tool agrees with itself (`NginxTrivy`):

* `NginxTrivy.purlSet_spdx_eq`, `NginxTrivy.edgeSet_eq`: Trivy's SPDX file lists the package URLs
  of its CycloneDX file and the image's own, and both have the same 320 dependency edges;
* `NginxTrivy.spdxDoc_purlFD`, `NginxTrivy.cdxDoc_purlFD`: the package-URL dependency holds in each.

Between the tools (`ToolPair`), the package URL is not a shared key, the name and version are:

* `ToolPair.trivyNv_mem_syftNv`, `ToolPair.syftNv_mem_trivyNv_or`, `ToolPair.libintl_not_mem`:
  Trivy's 149 (name, version) pairs are among Syft's, and Syft has one more, `libintl` 0.21;
* `ToolPair.card_samePurl`: only 32 of Trivy's 149 package URLs are, as strings, package URLs of
  Syft's document;
* `ToolPair.syft_bsdutils`, `ToolPair.trivy_bsdutils`: an example, `bsdutils`, whose epoch Syft
  writes in the version and Trivy in a qualifier;
* `ToolPair.trivyNvEdges_mem`, `ToolPair.card_syftOnly`: read on (name, version), each of Trivy's
  320 dependency edges is one of Syft's, and 80 of Syft's 400 are not Trivy's.

Which Debian fields the 80 edges come from (`Pre-Depends`, virtual packages) is read from Syft's
package metadata, which the data files do not hold; it is not checked here.
-/

@[expose] public section

namespace FunctionalDependency.SBOM.RealDocs

/-! ### Trivy's two documents -/

namespace NginxTrivy

open FunctionalDependency.SBOM.Data.NginxTrivy

/-- The index of the image's own package URL in `purls`. -/
def image : ℕ := 149

set_option maxHeartbeats 1600000 in
-- 150 package URLs compared two by two.
theorem purls_nodup : purls.Nodup := by decide +kernel

theorem spdx_keys_nodup : (spdxPkgs.map Prod.fst).Nodup := by decide +kernel

theorem cdx_keys_nodup : (cdxPkgs.map Prod.fst).Nodup := by decide +kernel

theorem spdx_keys_lt : ∀ x ∈ spdxPkgs.map Prod.fst, x < purls.length := by decide +kernel

theorem cdx_keys_lt : ∀ x ∈ cdxPkgs.map Prod.fst, x < purls.length := by decide +kernel

theorem image_eq : entry purls image = "pkg:oci/nginx@sha256:" ++
    "b85b19a40a81f79c2a7855efc75fdc67a57e82db7bc94041a90763dcabc4a6c6" ++
    "?arch=arm64&repository_url=index.docker.io%2Flibrary%2Fnginx" := by
  decide +kernel

/-- The SPDX file lists the package URLs of the CycloneDX file and the image's own. -/
theorem purlSet_spdx_eq :
    purlSet purls spdxPkgs = insert (entry purls image) (purlSet purls cdxPkgs) :=
  toFinset_map_eq_insert (l₁ := spdxPkgs.map Prod.fst) (l₂ := cdxPkgs.map Prod.fst) (k := image)
    (entry purls) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1600000 in
-- 320 edges looked up among 320, both ways.
set_option maxRecDepth 10000 in
/-- Both formats list the same dependency edges. -/
theorem edgeSet_eq : edgeSet purls spdxEdges = edgeSet purls cdxEdges :=
  toFinset_map_eq (l₁ := spdxEdges) (l₂ := cdxEdges)
    (fun e : ℕ × ℕ ↦ (entry purls e.1, entry purls e.2)) (by decide +kernel) (by decide +kernel)

/-- The package-URL dependency holds in the SPDX document. -/
theorem spdxDoc_purlFD (supplier : Fin spdxPkgs.length → String) :
    (toDoc purls spdxPkgs spdxEdges supplier).PurlFD :=
  toDoc_purlFD purls_nodup spdx_keys_nodup spdx_keys_lt supplier

/-- The package-URL dependency holds in the CycloneDX document. -/
theorem cdxDoc_purlFD (supplier : Fin cdxPkgs.length → String) :
    (toDoc purls cdxPkgs cdxEdges supplier).PurlFD :=
  toDoc_purlFD purls_nodup cdx_keys_nodup cdx_keys_lt supplier

theorem length_cdxPkgs : cdxPkgs.length = 149 := by decide +kernel

theorem length_cdxEdges : cdxEdges.length = 320 := by decide +kernel

end NginxTrivy

/-! ### Syft against Trivy -/

namespace ToolPair



/-- The name and version of the package of index `i` in a listing, `("", "")` if there is none. -/
def nv (pkgs : List (ℕ × String × String)) (i : ℕ) : String × String :=
  ((pkgs.find? fun p ↦ p.1 == i).map Prod.snd).getD ("", "")

/-- The package URL a listing gives to a name and version, `""` if there is none. -/
def purlOf (t : List String) (pkgs : List (ℕ × String × String)) (x : String × String) :
    String :=
  entry t (((pkgs.find? fun p ↦ p.2 == x).map Prod.fst).getD t.length)

/-- Syft's (name, version) pairs, CycloneDX file. -/
def syftNv : List (String × String) := Data.Nginx.cdxPkgs.map Prod.snd

/-- Trivy's (name, version) pairs, CycloneDX file. -/
def trivyNv : List (String × String) := Data.NginxTrivy.cdxPkgs.map Prod.snd

/-- Syft's dependency edges, read on (name, version). -/
def syftNvEdges : List ((String × String) × (String × String)) :=
  Data.Nginx.cdxEdges.map fun e ↦ (nv Data.Nginx.cdxPkgs e.1, nv Data.Nginx.cdxPkgs e.2)

/-- Trivy's dependency edges, read on (name, version). -/
def trivyNvEdges : List ((String × String) × (String × String)) :=
  Data.NginxTrivy.cdxEdges.map fun e ↦
    (nv Data.NginxTrivy.cdxPkgs e.1, nv Data.NginxTrivy.cdxPkgs e.2)

/-- Every end of a Syft edge is a listed package, so `nv` never falls back on `("", "")`. -/
theorem syft_edge_ends : ∀ e ∈ Data.Nginx.cdxEdges,
    e.1 ∈ Data.Nginx.cdxPkgs.map Prod.fst ∧ e.2 ∈ Data.Nginx.cdxPkgs.map Prod.fst := by
  decide +kernel

/-- Every end of a Trivy edge is a listed package. -/
theorem trivy_edge_ends : ∀ e ∈ Data.NginxTrivy.cdxEdges,
    e.1 ∈ Data.NginxTrivy.cdxPkgs.map Prod.fst ∧
      e.2 ∈ Data.NginxTrivy.cdxPkgs.map Prod.fst := by
  decide +kernel

/-- Each (name, version) of Trivy's is one of Syft's. -/
theorem trivyNv_mem_syftNv : ∀ x ∈ trivyNv, x ∈ syftNv := by decide +kernel

/-- Syft has one (name, version) more than Trivy, `libintl` 0.21 (from Maven). -/
theorem syftNv_mem_trivyNv_or : ∀ x ∈ syftNv, x = ("libintl", "0.21") ∨ x ∈ trivyNv := by
  decide +kernel

theorem libintl_not_mem : ("libintl", "0.21") ∉ trivyNv := by decide +kernel

set_option maxHeartbeats 1600000 in
-- 149 package URLs looked up among 150.
/-- Only 32 of Trivy's 149 package URLs are, as strings, package URLs of Syft's document: the same
package is written differently by the two tools. -/
theorem card_samePurl :
    (Data.NginxTrivy.cdxPkgs.filter fun p ↦
      Data.Nginx.cdxPkgs.any fun q ↦
        entry Data.Nginx.purls q.1 == entry Data.NginxTrivy.purls p.1).length = 32 := by
  decide +kernel

/-- Syft writes the epoch of `bsdutils` in the version, and adds the source package. -/
theorem syft_bsdutils :
    purlOf Data.Nginx.purls Data.Nginx.cdxPkgs ("bsdutils", "1:2.38.1-5+deb12u3") =
      "pkg:deb/debian/bsdutils@1%3A2.38.1-5%2Bdeb12u3?arch=arm64&distro=debian-12.9" ++
        "&upstream=util-linux%402.38.1-5%2Bdeb12u3" := by
  decide +kernel

/-- Trivy writes the epoch of `bsdutils` in a qualifier. -/
theorem trivy_bsdutils :
    purlOf Data.NginxTrivy.purls Data.NginxTrivy.cdxPkgs
        ("bsdutils", "1:2.38.1-5+deb12u3") =
      "pkg:deb/debian/bsdutils@2.38.1-5%2Bdeb12u3?arch=arm64&distro=debian-12.9&epoch=1" := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- 320 edges looked up among 400, each end found by name in a list of 150.
set_option maxRecDepth 10000 in
/-- Read on (name, version), each dependency edge of Trivy's is one of Syft's. -/
theorem trivyNvEdges_mem : ∀ e ∈ trivyNvEdges, e ∈ syftNvEdges := by decide +kernel

set_option maxHeartbeats 6400000 in
-- 400 edges looked up among 320.
set_option maxRecDepth 10000 in
/-- 80 of Syft's 400 dependency edges are not Trivy's. -/
theorem card_syftOnly :
    (syftNvEdges.filter fun e ↦ !trivyNvEdges.contains e).length = 80 := by
  decide +kernel

end ToolPair

end FunctionalDependency.SBOM.RealDocs
