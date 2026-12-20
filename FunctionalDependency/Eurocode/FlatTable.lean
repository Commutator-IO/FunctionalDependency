/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import LeanPool.RelationalDependencies.BoyceCodd
public import FunctionalDependency.Update
public import FunctionalDependency.Eurocode.Basic

/-!
# Why an analysis model has three tables

The BIM view of steel members is one flat table: bar, profile, grade, area, yield strength,
elastic modulus. Its three dependencies are `steelDeps`. The theory of functional dependencies
gives back the tables of the analytical view.

* `bar_isSuperkey`: the bar determines every column.
* `violates_profile`, `violates_grade`: the flat table is not in Boyce–Codd normal form. Splitting
  along the profile, then along the grade, leaves `sections`, `materials` and `bars`.
* `bcnf_sections`, `bcnf_materials`, `bcnf_bars`: these three are in normal form.
* `BimModel.sat_steelDeps_iff`: a BIM model satisfies `steelDeps` exactly when it satisfies the
  two dependencies of the bridge, and then the three tables lose nothing
  (`BimModel.lossless_tables`).
* `AnalyticalModel.gradeFD_flatten_setFy`, `BimModel.not_gradeFD_setFy`: correcting a yield
  strength in the material table is safe, correcting it on one member alone is not.
-/

@[expose] public section

namespace FunctionalDependency.Eurocode

open LeanPool.RelationalDependencies

/-- The columns of the flat table of steel members. -/
inductive Col
  /-- The bar. -/
  | bar
  /-- The profile name. -/
  | profile
  /-- The grade name. -/
  | grade
  /-- The cross-section area. -/
  | area
  /-- The yield strength. -/
  | fy
  /-- The elastic modulus. -/
  | E
  deriving DecidableEq

/-- A bar has one profile and one grade; the profile gives the area, the grade gives the yield
strength and the elastic modulus. -/
def steelDeps : List (Finset Col × Finset Col) :=
  [({Col.bar}, {Col.profile, Col.grade}), ({Col.profile}, {Col.area}),
    ({Col.grade}, {Col.fy, Col.E})]

/-- The columns of the flat table. -/
def columns : Finset Col :=
  {Col.bar, Col.profile, Col.grade, Col.area, Col.fy, Col.E}

/-- The columns of the section table. -/
def sections : Finset Col := {Col.profile, Col.area}

/-- The columns of the material table. -/
def materials : Finset Col := {Col.grade, Col.fy, Col.E}

/-- The columns of the table of bars. -/
def bars : Finset Col := {Col.bar, Col.profile, Col.grade}

/-- What remains once the section table is split off. -/
def withoutArea : Finset Col := {Col.bar, Col.profile, Col.grade, Col.fy, Col.E}

/-- The bar determines every column. -/
theorem bar_isSuperkey : IsSuperkey (deps steelDeps) columns {Col.bar} := by
  decide +kernel

/-- The flat table is not in normal form: the profile determines the area only. -/
theorem violates_profile : Violates (deps steelDeps) columns {Col.profile} := by
  decide +kernel

/-- Without the area it is still not: the grade determines the material properties only. -/
theorem violates_grade : Violates (deps steelDeps) withoutArea {Col.grade} := by
  decide +kernel

theorem bcnf_sections : BCNF (deps steelDeps) sections := by decide +kernel

theorem bcnf_materials : BCNF (deps steelDeps) materials := by decide +kernel

theorem bcnf_bars : BCNF (deps steelDeps) bars := by decide +kernel

/-- The first split gives the section table and the rest. -/
theorem split_profile :
    determined (deps steelDeps) columns {Col.profile} = sections ∧
      {Col.profile} ∪ (columns \ determined (deps steelDeps) columns {Col.profile}) =
        withoutArea := by
  rw [determined_eq]
  decide +kernel

/-- The second split gives the material table and the table of bars. -/
theorem split_grade :
    determined (deps steelDeps) withoutArea {Col.grade} = materials ∧
      {Col.grade} ∪ (withoutArea \ determined (deps steelDeps) withoutArea {Col.grade}) =
        bars := by
  rw [determined_eq]
  decide +kernel

/-- In every table that satisfies the three dependencies, the section table, the material table
and the table of bars lose nothing. -/
theorem lossless_tables {V : Type*} {T : Set (Col → V)}
    (hT : ∀ p ∈ deps steelDeps, Sat T p.1 p.2) :
    Lossless T columns [sections, materials, bars] := by
  have h₂ : Lossless T withoutArea ([materials] ++ [bars]) := by
    refine Lossless.split hT violates_grade.1 ?_ ?_
    · rw [split_grade.1]
      exact Lossless.refl T materials
    · rw [split_grade.2]
      exact Lossless.refl T bars
  refine Lossless.split (D₁ := [sections]) (D₂ := [materials, bars]) hT violates_profile.1 ?_ ?_
  · rw [split_profile.1]
    exact Lossless.refl T sections
  · rw [split_profile.2]
    exact h₂

/-! ## The BIM model as a flat table -/

/-- The row of a member: the member itself, two names, three numbers. -/
def BimModel.row (M : BimModel) (m : M.Member) : Col → M.Member ⊕ String ⊕ ℝ
  | .bar => .inl m
  | .profile => .inr (.inl (M.profile m))
  | .grade => .inr (.inl (M.grade m))
  | .area => .inr (.inr (M.area m))
  | .fy => .inr (.inr (M.fy m))
  | .E => .inr (.inr (M.E m))

/-- The flat table of a BIM model satisfies the three dependencies exactly when the grade
determines the material properties and the profile determines the area. -/
theorem BimModel.sat_steelDeps_iff (M : BimModel) :
    (∀ p ∈ deps steelDeps, Sat (Set.range M.row) p.1 p.2) ↔ M.GradeFD ∧ M.ProfileFD := by
  change (∀ p ∈ steelDeps, Sat (Set.range M.row) p.1 p.2) ↔ _
  simp only [steelDeps, List.forall_mem_cons, List.not_mem_nil,
    Sat, Agree, Set.forall_mem_range, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, BimModel.row, Sum.inl.injEq, Sum.inr.injEq, BimModel.GradeFD, BimModel.ProfileFD]
  constructor
  · rintro ⟨-, hp, hg, -⟩
    exact ⟨hg, hp⟩
  · rintro ⟨hg, hp⟩
    refine ⟨?_, hp, hg, fun _ h ↦ h.elim⟩
    rintro m n rfl
    exact ⟨rfl, rfl⟩

/-- **The three tables of the analysis model lose nothing** of a BIM model in which both
dependencies hold. -/
theorem BimModel.lossless_tables (M : BimModel) (hg : M.GradeFD) (hp : M.ProfileFD) :
    Lossless (Set.range M.row) columns [sections, materials, bars] :=
  Eurocode.lossless_tables (M.sat_steelDeps_iff.2 ⟨hg, hp⟩)

/-! ## Correcting a yield strength -/

/-- The analytical model with the yield strength of one material changed. -/
def AnalyticalModel.setFy (A : AnalyticalModel) [DecidableEq A.Material] (k : A.Material)
    (f : ℝ) : AnalyticalModel :=
  { A with fy := Function.update A.fy k f }

/-- In the material table the correction is safe: the flattened model still satisfies the
dependency. -/
theorem AnalyticalModel.gradeFD_flatten_setFy (A : AnalyticalModel) [DecidableEq A.Material]
    (k : A.Material) (f : ℝ) : (A.setFy k f).flatten.GradeFD :=
  (A.setFy k f).gradeFD_flatten

/-- The BIM model with the yield strength of one member changed. -/
def BimModel.setFy (M : BimModel) [DecidableEq M.Member] (m : M.Member) (f : ℝ) : BimModel :=
  { M with fy := Function.update M.fy m f }

/-- On one member alone it is not, when another member has the same grade. -/
theorem BimModel.not_gradeFD_setFy (M : BimModel) [DecidableEq M.Member] (hg : M.GradeFD)
    {m n : M.Member} (hmn : m ≠ n) (hgrade : M.grade m = M.grade n) {f : ℝ} (hf : f ≠ M.fy m) :
    ¬ (M.setFy m f).GradeFD :=
  fun h ↦ not_holds_update_row (X := M.grade) (fun a b hab ↦ (hg a b hab).1) hmn hgrade hf
    fun a b hab ↦ (h a b hab).1

end FunctionalDependency.Eurocode
