/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import LeanPool.RelationalDependencies.Closure
public import LeanPool.RelationalDependencies.Approximate

/-!
# Examples on steel members

Small examples of the general theory of Lean Pool, project `RelationalDependencies`, on the
attributes of a steel member and on the sample house of the corpus.

* Profile and grade together determine the area and the yield strength, by the three rules and by
  the closure algorithm; the profile alone does not give the yield strength.
* `defect_thirteen_five`: one profile name on 18 bars, with two sections, needs 5 bars removed.
-/

@[expose] public section

namespace FunctionalDependency

open LeanPool.RelationalDependencies

/-! ## The steel members -/

/-- The attributes of a steel member. -/
inductive Member
  | profile
  | grade
  | area
  | yieldStrength
  deriving DecidableEq

/-- Profile and grade together determine the area and the yield strength. -/
example :
    Derives {({Member.grade}, {Member.yieldStrength}), ({Member.profile}, {Member.area})}
      {Member.profile, Member.grade} {Member.area, Member.yieldStrength} := by
  apply derives_of_forall
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (Derives.refl (Y := {Member.profile}) (by simp)).trans (Derives.mem (by simp))
  · exact (Derives.refl (Y := {Member.grade}) (by simp)).trans (Derives.mem (by simp))

/-- The dependencies of the steel members: profile → area, grade → yield strength. -/
def memberDeps : List (Finset Member × Finset Member) :=
  [({Member.profile}, {Member.area}), ({Member.grade}, {Member.yieldStrength})]

-- Profile and grade determine everything; the profile alone does not give the yield strength.
example : Derives (deps memberDeps) {Member.profile, Member.grade}
    {Member.area, Member.yieldStrength} := by decide

example : ¬ Derives (deps memberDeps) {Member.profile} {Member.yieldStrength} := by decide

/-! ## Rows to remove -/

/-- One profile name on 18 bars, with one section on 13 of them and another on 5, as in the
sample house of the corpus: 5 bars have to be removed. -/
theorem defect_thirteen_five :
    defect (fun _ : Fin 18 ↦ ()) (fun r ↦ decide (r.val < 13)) = 5 := by
  decide +kernel

end FunctionalDependency
