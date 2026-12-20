/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.Basic

/-!
# Software bills of materials: a first SPDX ↔ CycloneDX bridge

Functional dependencies in the software bills of materials
that the EU Cyber Resilience Act (Regulation (EU) 2024/2847, Annex I, Part II) asks
manufacturers to draw up. Two formats are in use, SPDX (ISO/IEC 5962) and CycloneDX.

This file keeps a small common fragment of both, in `Set`:

* a document is a type of packages (SPDX) or components (CycloneDX), each with a name, a
  version, a supplier and a package URL, and a dependency relation between them;
* CycloneDX documents may also list services, which have no SPDX counterpart in this fragment.

What is proved:

* `SpdxDoc.toCdx_toSpdx`: SPDX → CycloneDX → SPDX is the identity, so no SPDX information of
  the fragment is lost;
* `CdxDoc.toSpdx_not_injective`, `CdxDoc.isEmpty_svc_of_eq_toCdx`: CycloneDX → SPDX forgets
  services, and a CycloneDX document comes from SPDX only if it lists none. This is what
  is lost from CycloneDX to SPDX;
* `SpdxDoc.exists_componentTable_iff`: the package attributes come from a component table keyed
  injectively by package URL exactly when the package URL determines name, version and
  supplier. This is
  `FunctionalDependency.exists_normalization_iff` with `purl` as the key.

Nothing here checks conformity with the regulation or with either specification; the field
names follow the common vocabulary of both formats, not their texts.
-/

@[expose] public section

namespace FunctionalDependency.SBOM

/-- The SPDX fragment: packages with their attributes and a dependency relation. -/
structure SpdxDoc where
  /-- The packages. -/
  Pkg : Type
  /-- Package name. -/
  name : Pkg → String
  /-- Package version. -/
  version : Pkg → String
  /-- Package supplier. -/
  supplier : Pkg → String
  /-- Package URL. -/
  purl : Pkg → String
  /-- `dependsOn p q`: package `p` depends on package `q`. -/
  dependsOn : Pkg → Pkg → Prop

/-- The CycloneDX fragment: components as in SPDX, plus services. -/
structure CdxDoc where
  /-- The components. -/
  Comp : Type
  /-- The services. -/
  Svc : Type
  /-- Component name. -/
  name : Comp → String
  /-- Component version. -/
  version : Comp → String
  /-- Component supplier. -/
  supplier : Comp → String
  /-- Component package URL. -/
  purl : Comp → String
  /-- `dependsOn c d`: component `c` depends on component `d`. -/
  dependsOn : Comp → Comp → Prop
  /-- Service name. -/
  svcName : Svc → String

/-- CycloneDX to SPDX: keep the components, drop the services. -/
def CdxDoc.toSpdx (D : CdxDoc) : SpdxDoc :=
  ⟨D.Comp, D.name, D.version, D.supplier, D.purl, D.dependsOn⟩

/-- SPDX to CycloneDX: the packages become components, with no service. -/
def SpdxDoc.toCdx (D : SpdxDoc) : CdxDoc :=
  ⟨D.Pkg, Empty, D.name, D.version, D.supplier, D.purl, D.dependsOn, fun e ↦ e.elim⟩

/-- The round trip from SPDX is the identity. -/
theorem SpdxDoc.toCdx_toSpdx (D : SpdxDoc) : D.toCdx.toSpdx = D := rfl

/-- The direct dependencies of a component are the same in both formats. -/
theorem CdxDoc.toSpdx_dependsOn (D : CdxDoc) (c d : D.Comp) :
    D.toSpdx.dependsOn c d ↔ D.dependsOn c d := Iff.rfl

/-- A CycloneDX document that comes from SPDX lists no service. -/
theorem CdxDoc.isEmpty_svc_of_eq_toCdx {D : CdxDoc} {S : SpdxDoc} (h : S.toCdx = D) :
    IsEmpty D.Svc := by
  subst h
  exact ⟨fun e ↦ Empty.elim e⟩

/-- The empty CycloneDX document with services of type `σ`. -/
def CdxDoc.servicesOnly (σ : Type) : CdxDoc :=
  ⟨Empty, σ, fun e ↦ e.elim, fun e ↦ e.elim, fun e ↦ e.elim, fun e ↦ e.elim,
    fun e _ ↦ e.elim, fun _ ↦ ""⟩

/-- **The obstruction.** Translating to SPDX forgets services: a document with one service and
a document with none have the same SPDX image. -/
theorem CdxDoc.toSpdx_not_injective :
    (CdxDoc.servicesOnly Unit).toSpdx = (CdxDoc.servicesOnly Empty).toSpdx ∧
      Nonempty (CdxDoc.servicesOnly Unit).Svc ∧ IsEmpty (CdxDoc.servicesOnly Empty).Svc :=
  ⟨rfl, ⟨()⟩, ⟨fun e ↦ e.elim⟩⟩

/-- The functional dependency of the package URL: two packages with the same URL have the same
name, version and supplier. -/
def SpdxDoc.PurlFD (D : SpdxDoc) : Prop :=
  ∀ p q, D.purl p = D.purl q →
    D.name p = D.name q ∧ D.version p = D.version q ∧ D.supplier p = D.supplier q

/-- **The component table exists.** The attributes of the packages come from a component table, keyed
injectively by package URL and with every component used, exactly when the package URL
determines name, version and supplier. -/
theorem SpdxDoc.exists_componentTable_iff (D : SpdxDoc) :
    (∃ (C : Type) (key : D.Pkg → C) (url : C → String) (attr : C → String × String × String),
        Function.Injective url ∧ Function.Surjective key ∧
        (∀ p, url (key p) = D.purl p) ∧
        ∀ p, attr (key p) = (D.name p, D.version p, D.supplier p)) ↔ D.PurlFD := by
  refine (exists_normalization_iff D.purl _).trans ?_
  simp only [SpdxDoc.PurlFD, Prod.mk.injEq]

end FunctionalDependency.SBOM
