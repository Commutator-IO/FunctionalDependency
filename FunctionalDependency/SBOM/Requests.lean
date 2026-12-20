/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.SBOM.Basic
public import FunctionalDependency.SBOM.Vex

/-!
# Two real SBOMs: `requests` and the nginx image

Syft 1.58.0 was run on two artefacts, with SPDX 2.3 and CycloneDX 1.7 outputs, and the files
compared with `scripts/sbom_compare.py`:

* a fresh Python 3.14 environment with `requests` 2.34.2: six PyPI packages (`requests`,
  `urllib3`, `idna`, `charset-normalizer`, `certifi`, and the installer `pip`), the same six
  package URLs and the same four dependency edges in both formats, no violation of the
  package-URL dependency. The environment's `ssl` module is linked to OpenSSL 3.6.4, which
  appears in neither file: a language-level SBOM does not see the TLS library;
* the image `nginx:1.27.3` (arm64): 151 packages with a package URL in SPDX (149 Debian packages,
  `libintl` from Maven, and the image itself), the same 150 without the image in CycloneDX, the
  same 400 dependency edges in both formats, no violation of the package-URL dependency; OpenSSL
  is listed (`openssl` and `libssl3`, version `3.0.15-1~deb12u1`, supplier `NOASSERTION`) as a
  native Debian build.

These counts come from the script; `RealDocs.lean` checks them in Lean on the documents
themselves (`Data/Requests.lean`, `Data/Nginx.lean`). This file proves:

* `requestsDoc_purlFD`: the `requests` SBOM (installer left out) satisfies the package-URL
  dependency, so by `SpdxDoc.exists_componentTable_iff` it comes from a component table;
* `requestsDoc_not_covers_openssl`: it does not list the TLS library its top-level component
  uses at run time;
* `nginx_openssl_not_wasm`: the OpenSSL entry of the nginx image, read with its target, is outside
  a proof about a WebAssembly build (`Vex.wasmProof`), whatever fault classes that proof covers;
* `exists_mergedTable_iff`: the criterion for a component table when some suppliers are unknown
  (`NOASSERTION` read as `none`).
-/

@[expose] public section

namespace FunctionalDependency.SBOM

/-- The five packages of the `requests` environment, the installer left out. -/
inductive ReqPkg
  | requests
  | urllib3
  | idna
  | charsetNormalizer
  | certifi
  deriving DecidableEq

/-- PyPI name of a package. -/
def ReqPkg.name : ReqPkg → String
  | .requests => "requests"
  | .urllib3 => "urllib3"
  | .idna => "idna"
  | .charsetNormalizer => "charset-normalizer"
  | .certifi => "certifi"

/-- Version installed on 2026-12-19. -/
def ReqPkg.version : ReqPkg → String
  | .requests => "2.34.2"
  | .urllib3 => "2.8.1"
  | .idna => "3.22"
  | .charsetNormalizer => "3.5.3"
  | .certifi => "2026.11.20"

/-- The SPDX view of the `requests` environment as Syft produced it: no supplier is asserted, and
`requests` depends on the four others. -/
def requestsDoc : SpdxDoc where
  Pkg := ReqPkg
  name := ReqPkg.name
  version := ReqPkg.version
  supplier _ := "NOASSERTION"
  purl p := "pkg:pypi/" ++ p.name ++ "@" ++ p.version
  dependsOn p q := p = .requests ∧ q ≠ .requests

/-- The `requests` SBOM satisfies the package-URL dependency. -/
theorem requestsDoc_purlFD : requestsDoc.PurlFD := by
  intro p q h
  cases p <;> cases q <;> simp_all [requestsDoc, ReqPkg.name, ReqPkg.version]

/-- A document covers a run-time dependency when it lists a package of that name. -/
def SpdxDoc.Covers (D : SpdxDoc) (n : String) : Prop :=
  ∃ p, D.name p = n

/-- **The TLS library is invisible.** `requests` uses OpenSSL through Python's `ssl` module, and
its SBOM lists no package of that name. -/
theorem requestsDoc_not_covers_openssl : ¬ requestsDoc.Covers "openssl" := by
  rintro ⟨p, hp⟩
  cases p <;> simp [requestsDoc, ReqPkg.name] at hp

/-- The OpenSSL entry of the nginx image, with the target its Debian build has. -/
def nginxOpenssl : Vex.Artefact :=
  ⟨"openssl", "3.0.15-1~deb12u1", .native, .other⟩

/-- **A listed component outside the proof.** A proof about the WebAssembly build does not apply to
the native OpenSSL of the nginx image. -/
theorem nginx_openssl_not_wasm {Fault : Type} (covers : Fault → Prop) :
    ¬ (Vex.wasmProof covers).applies nginxOpenssl :=
  fun h ↦ Vex.Target.noConfusion (h.1 : Vex.Target.native = Vex.Target.wasm32)

/-- **Normalising with unknown values.** Attributes `nv` and partially known suppliers `sup` come
from a table keyed injectively by package URL, with every entry used and with a supplier that
agrees with every asserted supplier, exactly when packages with the same URL have the same name
and version and never assert two different suppliers. -/
theorem exists_mergedTable_iff {P : Type} (purl : P → String) (nv : P → String × String)
    (sup : P → Option String) :
    (∃ (C : Type) (key : P → C) (url : C → String) (attr : C → String × String)
        (csup : C → Option String),
        Function.Injective url ∧ Function.Surjective key ∧ (∀ p, url (key p) = purl p) ∧
        (∀ p, attr (key p) = nv p) ∧ ∀ p s, sup p = some s → csup (key p) = some s) ↔
      ∀ p q, purl p = purl q → nv p = nv q ∧ ∀ s t, sup p = some s → sup q = some t → s = t := by
  constructor
  · rintro ⟨C, key, url, attr, csup, hinj, -, hu, ha, hs⟩ p q hpq
    have hk : key p = key q := hinj ((hu p).trans (hpq.trans (hu q).symm))
    refine ⟨by rw [← ha, ← ha, hk], fun s t hp hq ↦ ?_⟩
    have h1 := hs p s hp
    rw [hk, hs q t hq] at h1
    exact (Option.some_injective _ h1).symm
  · intro h
    classical
    refine ⟨Set.range purl, fun p ↦ ⟨purl p, p, rfl⟩, Subtype.val, fun c ↦ nv c.2.choose,
      fun c ↦ if hc : ∃ q, purl q = c.1 ∧ (sup q).isSome then sup hc.choose else none,
      Subtype.val_injective, fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, fun _ ↦ rfl, fun p ↦ ?_,
      fun p s hs ↦ ?_⟩
    · exact (h _ _ (Exists.choose_spec (p := fun q ↦ purl q = purl p) ⟨p, rfl⟩)).1
    · have hc : ∃ q, purl q = purl p ∧ (sup q).isSome := ⟨p, rfl, by simp [hs]⟩
      dsimp only
      rw [dite_eq_left hc]
      obtain ⟨hq1, hq2⟩ := hc.choose_spec
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hq2
      rw [ht, (h _ _ hq1).2 t s ht hs]

end FunctionalDependency.SBOM
