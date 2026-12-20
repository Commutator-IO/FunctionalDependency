/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import LeanPool.RelationalDependencies.Basic

/-!
# Updating a split table and a flat one

In the split form, changing an entry of the separate table keeps the dependency
(`holds_update_entry`). In the flat form, changing one row to a new value breaks it as soon as
another row has the same key (`not_holds_update_row`). `Holds` is Lean Pool's `LeanPool.RelationalDependencies.Holds`.
-/

@[expose] public section

namespace FunctionalDependency

open LeanPool.RelationalDependencies

variable {R M A B : Type*}

/-- **Split form.** After any change of one entry of the separate table, the rows still satisfy
the dependency. -/
theorem holds_update_entry [DecidableEq M] (key : R → M) {desig : M → A}
    (hinj : Function.Injective desig) (val : M → B) (m : M) (b : B) :
    Holds (fun r ↦ desig (key r)) (fun r ↦ Function.update val m b (key r)) :=
  fun _ _ h ↦ congrArg (Function.update val m b) (hinj h)

/-- The change reaches every row that refers to the entry, and no other. -/
theorem update_entry_apply [DecidableEq M] (key : R → M) (val : M → B) (m : M) (b : B) (r : R) :
    Function.update val m b (key r) = if key r = m then b else val (key r) :=
  Function.update_apply val m b (key r)

/-- **Flat form.** Changing the value on one row only breaks the dependency when another row has
the same key. -/
theorem not_holds_update_row [DecidableEq R] {X : R → A} {Y : R → B} (hY : Holds X Y) {r s : R}
    (hrs : r ≠ s) (hX : X r = X s) {b : B} (hb : b ≠ Y r) :
    ¬ Holds X (Function.update Y r b) := by
  intro h
  have h' := h r s hX
  rw [Function.update_self, Function.update_of_ne hrs.symm, ← hY r s hX] at h'
  exact hb h'

end FunctionalDependency
