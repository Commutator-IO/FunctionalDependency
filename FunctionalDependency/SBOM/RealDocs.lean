/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.SBOM.Basic
public import FunctionalDependency.SBOM.Requests
public import FunctionalDependency.SBOM.Data.Nginx
public import FunctionalDependency.SBOM.Data.Requests

/-!
# The two real SBOMs, checked in Lean

`Requests.lean` gives the counts of the SBOMs of `requests` 2.34.2 and of the image `nginx:1.27.3`
as `scripts/sbom_compare.py` printed them. Here the documents themselves are in Lean:
`scripts/sbom_to_lean.py` writes, for each artefact, the packages that carry a package URL and the
dependency edges of the SPDX file and of the CycloneDX file (`Data/Requests.lean`,
`Data/Nginx.lean`), the package URLs written once in a table `purls` and referred to by index.
Every fact below is then checked by the kernel (`decide +kernel`) on these lists; nothing is taken
from the script but the extraction itself.

Generic part:

* `toDoc`: a listing read as the SPDX fragment `SpdxDoc` of `Basic`, one package per entry, the
  suppliers left as a parameter (the generator does not extract them);
* `toDoc_purlFD`: if the table has no repetition and the entries have pairwise different package
  URLs, the package-URL dependency `SpdxDoc.PurlFD` holds, whatever the suppliers;
* `purlSet`, `edgeSet`: the package URLs and the dependency edges of a listing, as finite sets of
  strings and of pairs of strings; `toFinset_map_eq`, `card_purlSet`, `card_edgeSet` carry facts
  about indices to these sets.

`requests` (a virtual environment, the installer `pip` included):

* `Requests.purlSet_eq`, `Requests.edgeSet_eq`: both formats list the same six package URLs and
  the same four dependency edges;
* `Requests.spdxDoc_purlFD`, `Requests.cdxDoc_purlFD`: the package-URL dependency holds in each;
* `Requests.card_purlSet`, `Requests.card_edgeSet`, `Requests.length_spdxPkgs`, …: the counts;
* `Requests.requestsDoc_purl_mem`, `Requests.mem_edgeSet_iff`: the hand-written `requestsDoc` of
  `Requests.lean` (installer left out) lists package URLs of the real document and has exactly
  its dependency edges.

`nginx:1.27.3` (arm64):

* `Nginx.purlSet_spdx_eq`, `Nginx.imagePurl_not_mem`: the SPDX file lists the package URLs of the
  CycloneDX file and one more, the image's own (`pkg:oci/…`), which CycloneDX puts in its metadata
  without a package URL. The other 150 are 149 Debian packages and `libintl` from Maven;
* `Nginx.edgeSet_eq`: both formats have the same dependency edges;
* `Nginx.spdxDoc_purlFD`, `Nginx.cdxDoc_purlFD`: the package-URL dependency holds in each;
* `Nginx.card_spdx_purlSet` (151), `Nginx.card_cdx_purlSet` (150), `Nginx.card_edgeSet` (400),
  and the lengths of the four lists.
-/

@[expose] public section

namespace FunctionalDependency.SBOM.RealDocs

/-! ### Listings -/

/-- Entry `i` of a table of package URLs, `""` past its end. -/
def entry (t : List String) (i : ℕ) : String := t.getD i ""

/-- In a table without repetition, two indices in range with the same entry are equal. -/
theorem entry_inj {t : List String} (ht : t.Nodup) {i j : ℕ} (hi : i < t.length)
    (hj : j < t.length) (h : entry t i = entry t j) : i = j := by
  simp only [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at h
  exact ht.getElem_inj_iff.1 h

/-- A listing read as the SPDX fragment of `Basic`: one package per entry `(i, name, version)`,
with package URL `entry t i`, the given suppliers, and `p` depending on `q` when the pair of
their indices is an edge. -/
def toDoc (t : List String) (pkgs : List (ℕ × String × String)) (edges : List (ℕ × ℕ))
    (supplier : Fin pkgs.length → String) : SpdxDoc where
  Pkg := Fin pkgs.length
  name p := (pkgs[p.1]'p.2).2.1
  version p := (pkgs[p.1]'p.2).2.2
  supplier := supplier
  purl p := entry t (pkgs[p.1]'p.2).1
  dependsOn p q := ((pkgs[p.1]'p.2).1, (pkgs[q.1]'q.2).1) ∈ edges

/-- If the table has no repetition and the entries have pairwise different indices in range, the
package URL tells the packages of a listing apart. -/
theorem toDoc_purl_injective {t : List String} {pkgs : List (ℕ × String × String)}
    {edges : List (ℕ × ℕ)} (ht : t.Nodup) (hk : (pkgs.map Prod.fst).Nodup)
    (hlt : ∀ x ∈ pkgs.map Prod.fst, x < t.length) (supplier : Fin pkgs.length → String) :
    Function.Injective (toDoc t pkgs edges supplier).purl := by
  rintro (p : Fin pkgs.length) (q : Fin pkgs.length) h
  have hp := hlt _ (List.mem_map.2 ⟨_, List.getElem_mem p.2, rfl⟩)
  have hq := hlt _ (List.mem_map.2 ⟨_, List.getElem_mem q.2, rfl⟩)
  have h' : (pkgs[p.1]'p.2).1 = (pkgs[q.1]'q.2).1 := entry_inj ht hp hq h
  apply Fin.ext
  refine (hk.getElem_inj_iff (hi := by simp) (hj := by simp)).1 ?_
  simpa using h'

/-- **The package-URL dependency of a listing.** Under the same conditions, `SpdxDoc.PurlFD`
holds, whatever the suppliers. -/
theorem toDoc_purlFD {t : List String} {pkgs : List (ℕ × String × String)}
    {edges : List (ℕ × ℕ)} (ht : t.Nodup) (hk : (pkgs.map Prod.fst).Nodup)
    (hlt : ∀ x ∈ pkgs.map Prod.fst, x < t.length) (supplier : Fin pkgs.length → String) :
    (toDoc t pkgs edges supplier).PurlFD := by
  intro p q h
  obtain rfl := toDoc_purl_injective ht hk hlt supplier h
  exact ⟨rfl, rfl, rfl⟩

/-- The package URLs of a listing. -/
def purlSet (t : List String) (pkgs : List (ℕ × String × String)) : Finset String :=
  ((pkgs.map Prod.fst).map (entry t)).toFinset

/-- The dependency edges of a listing, as pairs of package URLs. -/
def edgeSet (t : List String) (edges : List (ℕ × ℕ)) : Finset (String × String) :=
  (edges.map fun e ↦ (entry t e.1, entry t e.2)).toFinset

/-- Two lists with the same elements have the same image. -/
theorem toFinset_map_eq {α β : Type*} [DecidableEq β] (f : α → β) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, x ∈ l₂) (h₂ : ∀ x ∈ l₂, x ∈ l₁) :
    (l₁.map f).toFinset = (l₂.map f).toFinset := by
  ext y
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, h₁ x hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, h₂ x hx, hy⟩⟩

/-- A list with the elements of another and one more element `k` has the image with `f k`
added. -/
theorem toFinset_map_eq_insert {α β : Type*} [DecidableEq β] (f : α → β) {l₁ l₂ : List α}
    {k : α} (h₁ : ∀ x ∈ l₁, x = k ∨ x ∈ l₂) (h₂ : ∀ x ∈ l₂, x ∈ l₁) (h₃ : k ∈ l₁) :
    (l₁.map f).toFinset = insert (f k) (l₂.map f).toFinset := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_insert, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases h₁ x hx with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨x, h, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨k, h₃, rfl⟩
    · exact ⟨x, h₂ x hx, rfl⟩

/-- The package URL of an index in range that no entry has is not a package URL of the
listing. -/
theorem entry_not_mem_purlSet {t : List String} {pkgs : List (ℕ × String × String)} {k : ℕ}
    (ht : t.Nodup) (hk : k < t.length) (hlt : ∀ x ∈ pkgs.map Prod.fst, x < t.length)
    (h : k ∉ pkgs.map Prod.fst) : entry t k ∉ purlSet t pkgs := by
  intro hm
  simp only [purlSet, List.mem_toFinset, List.mem_map] at hm
  obtain ⟨x, ⟨e, he, rfl⟩, hx⟩ := hm
  have hx' := hlt _ (List.mem_map.2 ⟨e, he, rfl⟩)
  exact h (List.mem_map.2 ⟨e, he, entry_inj ht hx' hk hx⟩)

/-- A listing with pairwise different indices in range has as many package URLs as entries. -/
theorem card_purlSet {t : List String} {pkgs : List (ℕ × String × String)} (ht : t.Nodup)
    (hk : (pkgs.map Prod.fst).Nodup) (hlt : ∀ x ∈ pkgs.map Prod.fst, x < t.length) :
    (purlSet t pkgs).card = pkgs.length := by
  have hn : ((pkgs.map Prod.fst).map (entry t)).Nodup :=
    hk.map_on fun x hx y hy h ↦ entry_inj ht (hlt x hx) (hlt y hy) h
  rw [purlSet, List.toFinset_card_of_nodup hn, List.length_map, List.length_map]

/-- A list of edges without repetition, with indices in range, has as many pairs of package URLs
as edges. -/
theorem card_edgeSet {t : List String} {edges : List (ℕ × ℕ)} (ht : t.Nodup)
    (he : edges.Nodup) (hlt : ∀ e ∈ edges, e.1 < t.length ∧ e.2 < t.length) :
    (edgeSet t edges).card = edges.length := by
  have hn : (edges.map fun e ↦ (entry t e.1, entry t e.2)).Nodup :=
    he.map_on fun x hx y hy h ↦ by
      have h1 : entry t x.1 = entry t y.1 := congrArg Prod.fst h
      have h2 : entry t x.2 = entry t y.2 := congrArg Prod.snd h
      exact Prod.ext (entry_inj ht (hlt x hx).1 (hlt y hy).1 h1)
        (entry_inj ht (hlt x hx).2 (hlt y hy).2 h2)
  rw [edgeSet, List.toFinset_card_of_nodup hn, List.length_map]

/-! ### `requests` 2.34.2 -/

namespace Requests

open FunctionalDependency.SBOM.Data.Requests

/-- The SPDX document of the environment. -/
def spdxDoc (supplier : Fin spdxPkgs.length → String) : SpdxDoc :=
  toDoc purls spdxPkgs spdxEdges supplier

/-- The CycloneDX document of the environment; Syft listed no service. -/
def cdxDoc (supplier : Fin cdxPkgs.length → String) : CdxDoc :=
  (toDoc purls cdxPkgs cdxEdges supplier).toCdx

theorem purls_nodup : purls.Nodup := by decide +kernel

theorem spdx_keys_nodup : (spdxPkgs.map Prod.fst).Nodup := by decide +kernel

theorem cdx_keys_nodup : (cdxPkgs.map Prod.fst).Nodup := by decide +kernel

theorem spdx_keys_lt : ∀ x ∈ spdxPkgs.map Prod.fst, x < purls.length := by decide +kernel

theorem cdx_keys_lt : ∀ x ∈ cdxPkgs.map Prod.fst, x < purls.length := by decide +kernel

theorem spdxEdges_nodup : spdxEdges.Nodup := by decide +kernel

theorem spdxEdges_lt : ∀ e ∈ spdxEdges, e.1 < purls.length ∧ e.2 < purls.length := by
  decide +kernel

/-- Both formats list the same package URLs. -/
theorem purlSet_eq : purlSet purls spdxPkgs = purlSet purls cdxPkgs :=
  toFinset_map_eq (l₁ := spdxPkgs.map Prod.fst) (l₂ := cdxPkgs.map Prod.fst) (entry purls)
    (by decide +kernel) (by decide +kernel)

/-- Both formats list the same dependency edges. -/
theorem edgeSet_eq : edgeSet purls spdxEdges = edgeSet purls cdxEdges :=
  toFinset_map_eq (l₁ := spdxEdges) (l₂ := cdxEdges)
    (fun e : ℕ × ℕ ↦ (entry purls e.1, entry purls e.2)) (by decide +kernel) (by decide +kernel)

/-- The package-URL dependency holds in the SPDX document. -/
theorem spdxDoc_purlFD (supplier : Fin spdxPkgs.length → String) :
    (spdxDoc supplier).PurlFD :=
  toDoc_purlFD purls_nodup spdx_keys_nodup spdx_keys_lt supplier

/-- The package-URL dependency holds in the CycloneDX document. -/
theorem cdxDoc_purlFD (supplier : Fin cdxPkgs.length → String) :
    (cdxDoc supplier).toSpdx.PurlFD :=
  toDoc_purlFD purls_nodup cdx_keys_nodup cdx_keys_lt supplier

theorem length_spdxPkgs : spdxPkgs.length = 6 := by decide +kernel

theorem length_cdxPkgs : cdxPkgs.length = 6 := by decide +kernel

theorem length_spdxEdges : spdxEdges.length = 4 := by decide +kernel

theorem length_cdxEdges : cdxEdges.length = 4 := by decide +kernel

/-- Six package URLs, in either format. -/
theorem card_purlSet : (purlSet purls spdxPkgs).card = 6 := by
  rw [RealDocs.card_purlSet purls_nodup spdx_keys_nodup spdx_keys_lt, length_spdxPkgs]

/-- Four dependency edges, in either format. -/
theorem card_edgeSet : (edgeSet purls spdxEdges).card = 4 := by
  rw [RealDocs.card_edgeSet purls_nodup spdxEdges_nodup spdxEdges_lt, length_spdxEdges]

/-- The package URLs of the hand-written `requestsDoc` are package URLs of the real document. -/
theorem requestsDoc_purl_mem (p : ReqPkg) : requestsDoc.purl p ∈ purlSet purls spdxPkgs := by
  cases p <;> decide +kernel

/-- The hand-written `requestsDoc` has exactly the dependency edges of the real document. -/
theorem mem_edgeSet_iff (p q : ReqPkg) :
    (requestsDoc.purl p, requestsDoc.purl q) ∈ edgeSet purls spdxEdges ↔
      requestsDoc.dependsOn p q := by
  change _ ↔ p = .requests ∧ q ≠ .requests
  cases p <;> cases q <;> decide +kernel

end Requests

/-! ### `nginx:1.27.3`, arm64 -/

namespace Nginx

open FunctionalDependency.SBOM.Data.Nginx

/-- The SPDX document of the image. -/
def spdxDoc (supplier : Fin spdxPkgs.length → String) : SpdxDoc :=
  toDoc purls spdxPkgs spdxEdges supplier

/-- The CycloneDX document of the image; Syft listed no service. -/
def cdxDoc (supplier : Fin cdxPkgs.length → String) : CdxDoc :=
  (toDoc purls cdxPkgs cdxEdges supplier).toCdx

/-- The index of the image's own package URL in `purls`. -/
def image : ℕ := 150

/-- The image's own package URL, which only the SPDX file lists. -/
def imagePurl : String := entry purls image

theorem imagePurl_eq : imagePurl = "pkg:oci/docker.io%2Flibrary%2Fnginx@sha256%3A" ++
    "b85b19a40a81f79c2a7855efc75fdc67a57e82db7bc94041a90763dcabc4a6c6?arch=arm64&tag=1.27.3" := by
  decide +kernel

set_option maxHeartbeats 1600000 in
-- 151 package URLs compared two by two: more than the default budget may be needed.
theorem purls_nodup : purls.Nodup := by decide +kernel

theorem spdx_keys_nodup : (spdxPkgs.map Prod.fst).Nodup := by decide +kernel

theorem cdx_keys_nodup : (cdxPkgs.map Prod.fst).Nodup := by decide +kernel

theorem spdx_keys_lt : ∀ x ∈ spdxPkgs.map Prod.fst, x < purls.length := by decide +kernel

theorem cdx_keys_lt : ∀ x ∈ cdxPkgs.map Prod.fst, x < purls.length := by decide +kernel

set_option maxHeartbeats 1600000 in
-- 400 edges compared two by two.
theorem spdxEdges_nodup : spdxEdges.Nodup := by decide +kernel

theorem spdxEdges_lt : ∀ e ∈ spdxEdges, e.1 < purls.length ∧ e.2 < purls.length := by
  decide +kernel

/-- The SPDX file lists the package URLs of the CycloneDX file and the image's own. -/
theorem purlSet_spdx_eq : purlSet purls spdxPkgs = insert imagePurl (purlSet purls cdxPkgs) :=
  toFinset_map_eq_insert (l₁ := spdxPkgs.map Prod.fst) (l₂ := cdxPkgs.map Prod.fst) (k := image)
    (entry purls) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The CycloneDX file does not list the image's own package URL. -/
theorem imagePurl_not_mem : imagePurl ∉ purlSet purls cdxPkgs :=
  entry_not_mem_purlSet purls_nodup (by decide +kernel) cdx_keys_lt (by decide +kernel)

set_option maxHeartbeats 1600000 in
-- 400 edges looked up among 400, both ways.
set_option maxRecDepth 10000 in
/-- Both formats list the same dependency edges. -/
theorem edgeSet_eq : edgeSet purls spdxEdges = edgeSet purls cdxEdges :=
  toFinset_map_eq (l₁ := spdxEdges) (l₂ := cdxEdges)
    (fun e : ℕ × ℕ ↦ (entry purls e.1, entry purls e.2)) (by decide +kernel) (by decide +kernel)

/-- The package-URL dependency holds in the SPDX document. -/
theorem spdxDoc_purlFD (supplier : Fin spdxPkgs.length → String) :
    (spdxDoc supplier).PurlFD :=
  toDoc_purlFD purls_nodup spdx_keys_nodup spdx_keys_lt supplier

/-- The package-URL dependency holds in the CycloneDX document. -/
theorem cdxDoc_purlFD (supplier : Fin cdxPkgs.length → String) :
    (cdxDoc supplier).toSpdx.PurlFD :=
  toDoc_purlFD purls_nodup cdx_keys_nodup cdx_keys_lt supplier

/-- By `SpdxDoc.exists_componentTable_iff`, the SPDX document comes from a component table keyed
injectively by package URL. -/
theorem spdxDoc_exists_componentTable (supplier : Fin spdxPkgs.length → String) :
    ∃ (C : Type) (key : (spdxDoc supplier).Pkg → C) (url : C → String)
      (attr : C → String × String × String),
      Function.Injective url ∧ Function.Surjective key ∧
        (∀ p, url (key p) = (spdxDoc supplier).purl p) ∧
        ∀ p, attr (key p) = ((spdxDoc supplier).name p, (spdxDoc supplier).version p,
          (spdxDoc supplier).supplier p) :=
  (spdxDoc supplier).exists_componentTable_iff.2 (spdxDoc_purlFD supplier)

theorem length_spdxPkgs : spdxPkgs.length = 151 := by decide +kernel

theorem length_cdxPkgs : cdxPkgs.length = 150 := by decide +kernel

theorem length_spdxEdges : spdxEdges.length = 400 := by decide +kernel

theorem length_cdxEdges : cdxEdges.length = 400 := by decide +kernel

/-- 151 package URLs in the SPDX file. -/
theorem card_spdx_purlSet : (purlSet purls spdxPkgs).card = 151 := by
  rw [RealDocs.card_purlSet purls_nodup spdx_keys_nodup spdx_keys_lt, length_spdxPkgs]

/-- 150 package URLs in the CycloneDX file. -/
theorem card_cdx_purlSet : (purlSet purls cdxPkgs).card = 150 := by
  rw [RealDocs.card_purlSet purls_nodup cdx_keys_nodup cdx_keys_lt, length_cdxPkgs]

/-- 400 dependency edges, in either format. -/
theorem card_edgeSet : (edgeSet purls spdxEdges).card = 400 := by
  rw [RealDocs.card_edgeSet purls_nodup spdxEdges_nodup spdxEdges_lt, length_spdxEdges]

end Nginx

end FunctionalDependency.SBOM.RealDocs
