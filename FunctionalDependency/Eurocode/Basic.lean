/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.Basic

/-!
# A BIM ↔ analytical bridge for steel members

Functional dependencies in structural engineering. Two views
of the same steel members:

* the **BIM view** (`BimModel`), as a Revit model exported to IFC would give it: physical
  members with a profile name, a steel grade name, a flag saying whether the member is
  structural, and the section and material properties written on each member;
* the **analytical view** (`AnalyticalModel`), as a structural analysis program (for instance
  Robot) holds it: bars pointing to a section table and a material table.

Two functional dependencies are at work: the grade name determines the yield strength and the
elastic modulus, and the profile name determines the cross-section area. Each is an instance of
`FunctionalDependency.exists_normalization_iff`.

## Main statements

* `AnalyticalModel.gradeFD_flatten`, `AnalyticalModel.profileFD_flatten`: flattening an
  analytical model gives a BIM model satisfying both functional dependencies.
* `BimModel.exists_tables_iff`: the member properties come from a section table and a material
  table, keyed injectively by name with every entry used, exactly when the grade name determines
  `f_y` and `E` and the profile name determines `A`.
* `BimModel.not_surjective_structural`, `twoMemberBim_not_surjective`: the obstruction. Members
  flagged non-structural (a partition wall, a façade panel) have no analytical counterpart, so
  the structural members do not cover the BIM model.
-/

@[expose] public section

namespace FunctionalDependency.Eurocode

/-- The BIM view of a set of members, with section and material properties written on each
member. -/
structure BimModel where
  /-- The physical members. -/
  Member : Type
  /-- Profile name, for instance `"IPE 300"`. -/
  profile : Member → String
  /-- Steel grade name, for instance `"S355"`. -/
  grade : Member → String
  /-- Whether the member belongs to the load-bearing structure. -/
  structural : Member → Prop
  /-- Cross-section area written on the member. -/
  area : Member → ℝ
  /-- Yield strength written on the member. -/
  fy : Member → ℝ
  /-- Elastic modulus written on the member. -/
  E : Member → ℝ

/-- The analytical view: bars pointing to a section table and a material table. -/
structure AnalyticalModel where
  /-- The bars. -/
  Bar : Type
  /-- The section table. -/
  Section : Type
  /-- The material table. -/
  Material : Type
  /-- The section of a bar. -/
  sec : Bar → Section
  /-- The material of a bar. -/
  mat : Bar → Material
  /-- Section name. -/
  secName : Section → String
  /-- Section area. -/
  area : Section → ℝ
  /-- Material name. -/
  matName : Material → String
  /-- Material yield strength. -/
  fy : Material → ℝ
  /-- Material elastic modulus. -/
  E : Material → ℝ
  /-- Section names are a key. -/
  secName_injective : Function.Injective secName
  /-- Material names are a key. -/
  matName_injective : Function.Injective matName
  /-- Every section is used by some bar. -/
  sec_surjective : Function.Surjective sec
  /-- Every material is used by some bar. -/
  mat_surjective : Function.Surjective mat

/-- The grade name determines yield strength and elastic modulus. -/
def BimModel.GradeFD (M : BimModel) : Prop :=
  ∀ m n, M.grade m = M.grade n → M.fy m = M.fy n ∧ M.E m = M.E n

/-- The profile name determines the cross-section area. -/
def BimModel.ProfileFD (M : BimModel) : Prop :=
  ∀ m n, M.profile m = M.profile n → M.area m = M.area n

/-- Flattening: write the section and material properties on each bar; every bar is
structural. -/
def AnalyticalModel.flatten (A : AnalyticalModel) : BimModel where
  Member := A.Bar
  profile b := A.secName (A.sec b)
  grade b := A.matName (A.mat b)
  structural _ := True
  area b := A.area (A.sec b)
  fy b := A.fy (A.mat b)
  E b := A.E (A.mat b)

theorem AnalyticalModel.gradeFD_flatten (A : AnalyticalModel) : A.flatten.GradeFD :=
  fun _ _ h ↦ by
    have h' := A.matName_injective h
    exact ⟨congrArg A.fy h', congrArg A.E h'⟩

theorem AnalyticalModel.profileFD_flatten (A : AnalyticalModel) : A.flatten.ProfileFD :=
  fun _ _ h ↦ congrArg A.area (A.secName_injective h)

/-- **The tables exist.** The member properties come from a material table keyed by grade
and a section table keyed by profile, both injective and with every entry used, exactly when
both functional dependencies hold. -/
theorem BimModel.exists_tables_iff (M : BimModel) :
    ((∃ (Mt : Type) (matOf : M.Member → Mt) (matName : Mt → String) (props : Mt → ℝ × ℝ),
        Function.Injective matName ∧ Function.Surjective matOf ∧
        (∀ m, matName (matOf m) = M.grade m) ∧ ∀ m, props (matOf m) = (M.fy m, M.E m)) ∧
      (∃ (Sc : Type) (secOf : M.Member → Sc) (secName : Sc → String) (area : Sc → ℝ),
        Function.Injective secName ∧ Function.Surjective secOf ∧
        (∀ m, secName (secOf m) = M.profile m) ∧ ∀ m, area (secOf m) = M.area m)) ↔
      M.GradeFD ∧ M.ProfileFD :=
  Iff.and ((exists_normalization_iff M.grade _).trans
      (by simp only [BimModel.GradeFD, Prod.mk.injEq]))
    (exists_normalization_iff M.profile M.area)

/-- **The obstruction.** If some member is not structural, the structural members, which are
the only ones an analytical model receives, do not cover the BIM model. -/
theorem BimModel.not_surjective_structural (M : BimModel) (h : ∃ m, ¬ M.structural m) :
    ¬ Function.Surjective (Subtype.val : {m // M.structural m} → M.Member) := by
  rintro hs
  obtain ⟨m, hm⟩ := h
  obtain ⟨⟨n, hn⟩, rfl⟩ := hs m
  exact hm hn

/-- A flattened analytical model has only structural members. -/
theorem AnalyticalModel.structural_flatten (A : AnalyticalModel) (b : A.flatten.Member) :
    A.flatten.structural b :=
  trivial

/-- Two members: a beam (`true`, IPE 300 in S355) and a partition wall (`false`). -/
noncomputable def twoMemberBim : BimModel where
  Member := Bool
  profile b := if b then "IPE 300" else "wall"
  grade b := if b then "S355" else "masonry"
  structural b := b = true
  area b := if b then 5381 else 0
  fy b := if b then 355 else 0
  E b := if b then 210000 else 0

/-- The wall of `twoMemberBim` has no analytical counterpart, so no analytical model is the
whole BIM model. -/
theorem twoMemberBim_not_surjective :
    ¬ Function.Surjective
      (Subtype.val : {m // twoMemberBim.structural m} → twoMemberBim.Member) :=
  twoMemberBim.not_surjective_structural ⟨false, by simp [twoMemberBim]⟩

/-- No flattened analytical model is isomorphic, as a set of members preserving the structural
flag, to `twoMemberBim`. -/
theorem not_exists_flatten_twoMemberBim :
    ¬ ∃ (A : AnalyticalModel) (e : A.Bar ≃ twoMemberBim.Member),
      ∀ b, twoMemberBim.structural (e b) := by
  rintro ⟨A, e, he⟩
  obtain ⟨b, hb⟩ := e.surjective false
  have h := he b
  rw [hb] at h
  exact Bool.false_ne_true h

end FunctionalDependency.Eurocode
