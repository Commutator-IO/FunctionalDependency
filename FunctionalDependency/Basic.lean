/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Functional dependencies and lossless decomposition

A table is a type of rows `R` with attributes, functions out of `R`. The functional dependency
`X → Y` holds when two rows with the same `X` have the same `Y`. This file proves, for every
table and every pair of attributes, the two facts on which the normal forms of relational
databases rest.

* `exists_normalization_iff`: the values of `Y` come from a separate table keyed injectively by
  `X`, with every entry used, exactly when `X → Y` holds. The separate table is unique up to a
  unique bijection (`exists_equiv_range`).
* `join_proj_eq_of_fd` (Heath, 1971): a relation on three attributes in which the first
  determines the second is the join of its projections on the first two and on the first and
  third. Without the dependency the join can add rows (`exists_join_proj_ne`), and the
  dependency is not necessary (`join_proj_univ`, `not_fd_univ`): the exact condition is a
  multivalued dependency (Fagin, 1977): `join_proj_eq_iff_mvd`.

`check` decides the dependency on a finite list of rows (`check_iff`).

`Holds X Y` is Mathlib's `Function.FactorsThrough Y X` (`holds_iff_factorsThrough`), and with a
nonempty codomain it says that `Y` is a function of `X` (`holds_iff_exists_comp`).

## References

* I. J. Heath, *Unacceptable file operations in a relational data base*, Proc. 1971 ACM SIGFIDET
  Workshop on Data Description, Access and Control, p. 19, doi:10.1145/1734714.1734717.
* R. Fagin, *Multivalued dependencies and a new normal form for relational databases*, ACM TODS
  2 (1977), 262–278, doi:10.1145/320557.320571.
-/

@[expose] public section

namespace FunctionalDependency

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}

/-- The functional dependency `X → Y` on the rows `R`: rows with the same `X` have the same
`Y`. -/
def Holds (X : R → A) (Y : R → B) : Prop :=
  ∀ r s, X r = X s → Y r = Y s

theorem holds_iff_factorsThrough (X : R → A) (Y : R → B) :
    Holds X Y ↔ Function.FactorsThrough Y X :=
  ⟨fun h _ _ hrs ↦ h _ _ hrs, fun h _ _ hrs ↦ h hrs⟩

theorem holds_iff_exists_comp [Nonempty B] (X : R → A) (Y : R → B) :
    Holds X Y ↔ ∃ f : A → B, Y = f ∘ X := by
  rw [holds_iff_factorsThrough]
  exact Function.factorsThrough_iff Y

/-- A key determines every attribute. -/
theorem holds_of_injective {X : R → A} (hX : Function.Injective X) (Y : R → B) : Holds X Y :=
  fun _ _ h ↦ congrArg Y (hX h)

/-- **Lossless normalisation.** The values of `Y` come from a separate table `M`, keyed by an
injective `desig` with every entry used, exactly when `X → Y` holds. -/
theorem exists_normalization_iff (X : R → A) (Y : R → B) :
    (∃ (M : Type v) (key : R → M) (desig : M → A) (val : M → B),
        Function.Injective desig ∧ Function.Surjective key ∧
        (∀ r, desig (key r) = X r) ∧ ∀ r, val (key r) = Y r) ↔
      ∀ r s, X r = X s → Y r = Y s := by
  constructor
  · rintro ⟨M, key, desig, val, hinj, -, hd, hv⟩ r s h
    rw [← hv, ← hv, hinj ((hd r).trans (h.trans (hd s).symm))]
  · intro h
    refine ⟨Set.range X, fun r ↦ ⟨X r, r, rfl⟩, Subtype.val,
      fun m ↦ Y (Classical.choose m.2), Subtype.val_injective, ?_, fun _ ↦ rfl, fun r ↦ ?_⟩
    · rintro ⟨_, r, rfl⟩
      exact ⟨r, rfl⟩
    · exact h _ _ (Classical.choose_spec (⟨X r, r, rfl⟩ : Set.range X).2)

/-- The same statement with `Holds`. -/
theorem exists_normalization_iff_holds (X : R → A) (Y : R → B) :
    (∃ (M : Type v) (key : R → M) (desig : M → A) (val : M → B),
        Function.Injective desig ∧ Function.Surjective key ∧
        (∀ r, desig (key r) = X r) ∧ ∀ r, val (key r) = Y r) ↔ Holds X Y :=
  exists_normalization_iff X Y

/-- **The separate table is unique.** With an injective `desig` and every entry used, the
entries are in bijection with the values of the key that occur. -/
theorem exists_equiv_range {M : Type*} (key : R → M) (desig : M → A)
    (hinj : Function.Injective desig) (hsurj : Function.Surjective key) :
    ∃ e : M ≃ Set.range (fun r ↦ desig (key r)), ∀ m, (e m : A) = desig m := by
  have hmem : ∀ m, desig m ∈ Set.range (fun r ↦ desig (key r)) := fun m ↦ by
    obtain ⟨r, rfl⟩ := hsurj m
    exact ⟨r, rfl⟩
  refine ⟨Equiv.ofBijective (fun m ↦ ⟨desig m, hmem m⟩) ⟨fun m m' h ↦ hinj ?_, ?_⟩,
    fun _ ↦ rfl⟩
  · exact congrArg Subtype.val h
  · rintro ⟨_, r, rfl⟩
    exact ⟨key r, rfl⟩

/-! ## The check as an algorithm -/

/-- The dependency from the first to the second component, checked on a finite list of rows by
comparing every pair. -/
def check {K V : Type*} [DecidableEq K] [DecidableEq V] (rows : List (K × V)) : Bool :=
  rows.all fun p ↦ rows.all fun q ↦ !(p.1 == q.1) || p.2 == q.2

theorem check_iff {K V : Type*} [DecidableEq K] [DecidableEq V] (rows : List (K × V)) :
    check rows = true ↔ ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2 := by
  simp [check, imp_iff_not_or]

-- Grades 355 and 235 with their densities: the dependency holds.
example : check ([(355, 7850), (355, 7850), (235, 7850)] : List (ℕ × ℕ)) = true := by decide

-- Grade 355 with two densities: it fails.
example : check ([(355, 7850), (355, 7800)] : List (ℕ × ℕ)) = false := by decide

/-! ## Heath's theorem -/

section Heath

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The projection of a relation on its first two attributes. -/
def projAB (T : Set (α × β × γ)) : Set (α × β) :=
  {p | ∃ c, (p.1, p.2, c) ∈ T}

/-- The projection of a relation on its first and third attributes. -/
def projAC (T : Set (α × β × γ)) : Set (α × γ) :=
  {p | ∃ b, (p.1, b, p.2) ∈ T}

/-- The natural join of two relations on their first attribute. -/
def join (S : Set (α × β)) (U : Set (α × γ)) : Set (α × β × γ) :=
  {t | (t.1, t.2.1) ∈ S ∧ (t.1, t.2.2) ∈ U}

/-- The functional dependency from the first attribute to the second. -/
def FD (T : Set (α × β × γ)) : Prop :=
  ∀ a b c b' c', (a, b, c) ∈ T → (a, b', c') ∈ T → b = b'

theorem subset_join_proj (T : Set (α × β × γ)) : T ⊆ join (projAB T) (projAC T) :=
  fun ⟨_, b, c⟩ ht ↦ ⟨⟨c, ht⟩, ⟨b, ht⟩⟩

/-- **Heath's theorem.** If the first attribute determines the second, the relation is the join
of its two projections: splitting it in two loses nothing. -/
theorem join_proj_eq_of_fd {T : Set (α × β × γ)} (h : FD T) :
    join (projAB T) (projAC T) = T := by
  refine Set.Subset.antisymm ?_ (subset_join_proj T)
  rintro ⟨a, b, c⟩ ⟨⟨c', hc'⟩, ⟨b', hb'⟩⟩
  obtain rfl : b = b' := h a b c' b' c hc' hb'
  exact hb'

/-- Without the dependency, the join can add a row. -/
theorem exists_join_proj_ne :
    ∃ T : Set (ℕ × ℕ × ℕ), join (projAB T) (projAC T) ≠ T := by
  let T : Set (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 1, 1)}
  have hmem : ((0, 0, 1) : ℕ × ℕ × ℕ) ∈ join (projAB T) (projAC T) :=
    ⟨⟨0, by simp [T]⟩, ⟨1, by simp [T]⟩⟩
  refine ⟨T, fun h ↦ ?_⟩
  rw [h] at hmem
  simp [T] at hmem

/-- The full relation is the join of its projections… -/
theorem join_proj_univ :
    join (projAB (Set.univ : Set (Unit × Bool × Bool)))
      (projAC (Set.univ : Set (Unit × Bool × Bool))) = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  exact ⟨⟨t.2.2, Set.mem_univ _⟩, ⟨t.2.1, Set.mem_univ _⟩⟩

/-- …although its first attribute does not determine the second. -/
theorem not_fd_univ : ¬ FD (Set.univ : Set (Unit × Bool × Bool)) :=
  fun h ↦ Bool.false_ne_true (h () false false true false trivial trivial)

/-- The multivalued dependency from the first attribute to the second: whenever two rows share
the first attribute, swapping their third attributes gives rows of the relation. -/
def MVD (T : Set (α × β × γ)) : Prop :=
  ∀ a b c b' c', (a, b, c) ∈ T → (a, b', c') ∈ T → (a, b, c') ∈ T

theorem mvd_of_fd {T : Set (α × β × γ)} (h : FD T) : MVD T := by
  intro a b c b' c' h₁ h₂
  obtain rfl := h a b c b' c' h₁ h₂
  exact h₂

/-- **Fagin's theorem.** A relation is the join of its two projections exactly when the
multivalued dependency holds. -/
theorem join_proj_eq_iff_mvd {T : Set (α × β × γ)} :
    join (projAB T) (projAC T) = T ↔ MVD T := by
  constructor
  · intro h a b c b' c' h₁ h₂
    have hj : (a, b, c') ∈ join (projAB T) (projAC T) := ⟨⟨c, h₁⟩, ⟨b', h₂⟩⟩
    rwa [h] at hj
  · intro h
    refine Set.Subset.antisymm ?_ (subset_join_proj T)
    rintro ⟨a, b, c⟩ ⟨⟨c', hc'⟩, ⟨b', hb'⟩⟩
    exact h a b c' b' c hc' hb'

theorem mvd_univ : MVD (Set.univ : Set (Unit × Bool × Bool)) :=
  fun _ _ _ _ _ _ _ ↦ trivial

end Heath

end FunctionalDependency
