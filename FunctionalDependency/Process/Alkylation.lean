/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.Basic

/-!
# A refinery stream: alkylation, element balances and isomers

Alkylation units of oil refineries combine isobutane with butenes into a branched octane used in
gasoline. With 1-butene and 2,2,4-trimethylpentane (isooctane) the overall reaction is

  `i-C₄H₁₀ + C₄H₈ → C₈H₁₈`,

and the feed also carries n-butane, an isomer of isobutane that does not take part.

A stream is described by a bill of materials whose lines name components. Two keys are in use:
the component itself and its molecular formula, which is what an element or mass balance needs.
This file states both bridges with `exists_normalization_iff`:

* `alkylation_balanced`, `mass_balanced_of_balanced`, `alkylation_mass_balanced`: the reaction
  balances every element, and an element balance gives the mass balance for any atomic masses;
* `exists_formulaTable_molarMass`: the molar mass of each line comes from a table keyed
  injectively by formula, because the molar mass depends on the formula alone;
* `formula_not_injective`, `not_exists_formulaTable_tertiary`: isobutane and n-butane have the
  same formula, so a table keyed by formula cannot carry what tells them apart. Here that is the
  tertiary carbon of isobutane, the site of the reaction.

The formulas and the tertiary carbons are facts of structural chemistry; the atomic masses are
the conventional values of IUPAC, and no result depends on them.
-/

@[expose] public section

namespace FunctionalDependency.Process

/-- The elements of the stream. -/
inductive Element
  | C
  | H
  deriving DecidableEq, Repr

/-- The components of the stream. -/
inductive Species
  | isobutane
  | nButane
  | butene
  | isooctane
  deriving DecidableEq, Repr

open Element Species

instance : Fintype Element := ⟨{C, H}, fun x ↦ by cases x <;> simp⟩

instance : Fintype Species :=
  ⟨{isobutane, nButane, butene, isooctane}, fun x ↦ by cases x <;> simp⟩

/-- The elements, listed. -/
theorem univ_element : (Finset.univ : Finset Element) = {C, H} := rfl

/-- The components, listed. -/
theorem univ_species : (Finset.univ : Finset Species) =
    {isobutane, nButane, butene, isooctane} := rfl

/-- Molecular formulas: isobutane and n-butane are C₄H₁₀, 1-butene C₄H₈, isooctane C₈H₁₈. -/
def formula : Species → Element → ℕ
  | isobutane, C => 4
  | isobutane, H => 10
  | nButane, C => 4
  | nButane, H => 10
  | butene, C => 4
  | butene, H => 8
  | isooctane, C => 8
  | isooctane, H => 18

/-- Stoichiometric coefficients of `i-C₄H₁₀ + C₄H₈ → C₈H₁₈`; n-butane does not react. -/
def nu : Species → ℤ
  | isobutane => -1
  | nButane => 0
  | butene => -1
  | isooctane => 1

/-- Whether the molecule has a carbon bonded to exactly three carbons. -/
def tertiary : Species → Bool
  | isobutane => true
  | nButane => false
  | butene => false
  | isooctane => true

/-- The reaction balances carbon and hydrogen. -/
theorem alkylation_balanced (e : Element) : ∑ s, nu s * (formula s e : ℤ) = 0 := by
  rw [univ_species]
  cases e <;> simp [nu, formula]

/-- An element balance gives a mass balance, whatever the atomic masses. -/
theorem mass_balanced_of_balanced {S E : Type} [Fintype S] [Fintype E] (n : S → E → ℕ)
    (ν : S → ℤ) (m : E → ℚ) (h : ∀ e, ∑ s, ν s * (n s e : ℤ) = 0) :
    ∑ s, (ν s : ℚ) * ∑ e, (n s e : ℚ) * m e = 0 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul]
  have he := congrArg (fun z : ℤ ↦ (z : ℚ)) (h e)
  push_cast at he
  rw [he, zero_mul]

/-- Conventional atomic masses (IUPAC), in g/mol. -/
noncomputable def atomicMass : Element → ℚ
  | C => 12011 / 1000
  | H => 1008 / 1000

/-- The molar mass of a formula. -/
noncomputable def massOf (f : Element → ℕ) : ℚ := ∑ e, (f e : ℚ) * atomicMass e

/-- The molar mass of a component. -/
noncomputable def molarMass (s : Species) : ℚ := massOf (formula s)

/-- The alkylation conserves mass. -/
theorem alkylation_mass_balanced : ∑ s, (nu s : ℚ) * molarMass s = 0 :=
  mass_balanced_of_balanced formula nu atomicMass alkylation_balanced

/-- Isobutane and n-butane have the same formula. -/
theorem formula_isobutane_eq_nButane : formula isobutane = formula nButane := by
  funext e
  cases e <;> rfl

/-- The formula does not determine the component. -/
theorem formula_not_injective : ¬ Function.Injective formula :=
  fun h ↦ absurd (h formula_isobutane_eq_nButane) (by decide)

/-- The molar masses of the lines of a stream come from a table keyed injectively by formula. -/
theorem exists_formulaTable_molarMass {L : Type} (comp : L → Species) :
    ∃ (T : Type) (row : L → T) (key : T → Element → ℕ) (attr : T → ℚ),
      Function.Injective key ∧ Function.Surjective row ∧
      (∀ l, key (row l) = formula (comp l)) ∧ ∀ l, attr (row l) = molarMass (comp l) :=
  (exists_normalization_iff (fun l ↦ formula (comp l))
    (fun l ↦ molarMass (comp l))).2 fun _ _ h ↦ congrArg massOf h

/-- **The obstruction.** A stream with an isobutane line and an n-butane line has no table keyed
injectively by formula that carries the tertiary carbon. -/
theorem not_exists_formulaTable_tertiary {L : Type} (comp : L → Species) (a b : L)
    (ha : comp a = isobutane) (hb : comp b = nButane) :
    ¬ ∃ (T : Type) (row : L → T) (key : T → Element → ℕ) (attr : T → Bool),
      Function.Injective key ∧ Function.Surjective row ∧
      (∀ l, key (row l) = formula (comp l)) ∧ ∀ l, attr (row l) = tertiary (comp l) := by
  intro hT
  have h := (exists_normalization_iff (fun l ↦ formula (comp l))
    (fun l ↦ tertiary (comp l))).1 hT a b (by simp only [ha, hb, formula_isobutane_eq_nButane])
  simp [ha, hb, tertiary] at h

/-! ## Kinetics

The concentrations of a reactor follow `c' = ν r`, a first-order system whose rate `r` depends on
the state. The element balance makes the amount of each element constant along every trajectory,
whatever the rate law. Lumping species into groups gives an exact model of the groups exactly when
the velocity of the groups depends on the groups alone: the functional dependency again, now on a
vector field. Lumping the alkylation by formula is not exact, since the rate depends on isobutane
and not on n-butane. -/

/-- Along any solution of `c' = ν r`, a balanced reaction keeps the amount of each element. -/
theorem elements_conserved {S E : Type} [Fintype S] (n : S → E → ℕ) (ν : S → ℤ)
    (h : ∀ e, ∑ s, ν s * (n s e : ℤ) = 0) (c : ℝ → S → ℝ) (r : ℝ → ℝ)
    (hc : ∀ s t, HasDerivAt (fun t ↦ c t s) ((ν s : ℝ) * r t) t) (e : E) (t₀ t : ℝ) :
    ∑ s, c t s * (n s e : ℝ) = ∑ s, c t₀ s * (n s e : ℝ) := by
  have hd : ∀ t, HasDerivAt (fun t ↦ ∑ s, c t s * (n s e : ℝ)) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t ↦ ∑ s, c t s * (n s e : ℝ))
        (∑ s, (ν s : ℝ) * r t * (n s e : ℝ)) t :=
      (HasDerivAt.sum (u := Finset.univ) fun s _ ↦ (hc s t).mul_const (n s e : ℝ))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
          (Finset.sum_apply x Finset.univ fun s y ↦ c y s * (n s e : ℝ)).symm)
    have he := congrArg (fun z : ℤ ↦ (z : ℝ)) (h e)
    push_cast at he
    have h2 : ∑ s, (ν s : ℝ) * r t * (n s e : ℝ) = 0 := by
      calc ∑ s, (ν s : ℝ) * r t * (n s e : ℝ) = (∑ s, (ν s : ℝ) * (n s e : ℝ)) * r t := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = 0 := by rw [he, zero_mul]
    exact h1.congr_deriv h2
  have hdiff : Differentiable ℝ (fun t ↦ ∑ s, c t s * (n s e : ℝ)) :=
    fun t ↦ (hd t).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun t ↦ (hd t).deriv) t t₀

/-- In the alkylation reactor, carbon and hydrogen are conserved. -/
theorem alkylation_elements_conserved (c : ℝ → Species → ℝ) (r : ℝ → ℝ)
    (hc : ∀ s t, HasDerivAt (fun t ↦ c t s) ((nu s : ℝ) * r t) t) (e : Element) (t₀ t : ℝ) :
    ∑ s, c t s * (formula s e : ℝ) = ∑ s, c t₀ s * (formula s e : ℝ) :=
  elements_conserved formula nu alkylation_balanced c r hc e t₀ t

/-- **Exact lumping.** The velocity `F` of the groups is a function of the groups `L` exactly when
two states with the same groups have the same velocity. -/
theorem exists_lumped_iff {X Y Z : Type} [Nonempty Z] (L : X → Y) (F : X → Z) :
    (∃ g : Y → Z, ∀ x, g (L x) = F x) ↔ ∀ x₁ x₂, L x₁ = L x₂ → F x₁ = F x₂ := by
  constructor
  · rintro ⟨g, hg⟩ x₁ x₂ h
    rw [← hg, ← hg, h]
  · intro h
    exact ⟨Function.extend L F fun _ ↦ Classical.arbitrary Z,
      fun x ↦ Function.FactorsThrough.extend_apply h _ x⟩

/-- An exact lumping by a linear map turns every solution into a solution of the lumped model. -/
theorem hasDerivAt_lumped {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (f : X → X) (g : Y → Y)
    (hg : ∀ x, g (L x) = L (f x)) (c : ℝ → X) (hc : ∀ t, HasDerivAt c (f (c t)) t) (t : ℝ) :
    HasDerivAt (fun t ↦ L (c t)) (g (L (c t))) t := by
  rw [hg]
  exact L.hasFDerivAt.comp_hasDerivAt t (hc t)

/-- Lumping by formula: C₄H₁₀ gathers isobutane and n-butane. -/
def lumpByFormula (c : Species → ℝ) : ℝ × ℝ × ℝ :=
  (c isobutane + c nButane, c butene, c isooctane)

/-- The mass-action velocity of the alkylation, with rate constant `k`. -/
def rateField (k : ℝ) (c : Species → ℝ) : Species → ℝ :=
  fun s ↦ (nu s : ℝ) * (k * c isobutane * c butene)

/-- **The obstruction, dynamically.** With a nonzero rate constant, no model on the formula
groups reproduces the alkylation kinetics. -/
theorem not_exists_lumped_byFormula {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ∀ c, g (lumpByFormula c) = lumpByFormula (rateField k c) := by
  intro hg
  have h := (exists_lumped_iff lumpByFormula fun c ↦ lumpByFormula (rateField k c)).1 hg
  have := h (fun s ↦ if s = nButane ∨ s = isooctane then (0 : ℝ) else 1)
    (fun s ↦ if s = isobutane ∨ s = isooctane then (0 : ℝ) else 1) (by simp [lumpByFormula])
  simp [lumpByFormula, rateField, nu, hk] at this

/-! ## The unit

An alkylation unit has several stages: the reactor, then a deisobutanizer whose overhead
isobutane is recycled to the reactor, then a debutanizer whose overhead n-butane leaves the unit
and whose bottoms are the alkylate. Only the reactor changes the composition; the columns split
streams. Element balances add up over the stages, recycle included, and the columns need what
the formula forgets: the deisobutanizer sends isobutane up and n-butane down. -/

/-- A flowsheet balances every element when each of its stages does: only the net productions
of the stages add up, so recycles cancel. -/
theorem flowsheet_balanced {U S E : Type} [Fintype U] [Fintype S] (n : S → E → ℕ)
    (p : U → S → ℤ) (h : ∀ u e, ∑ s, p u s * (n s e : ℤ) = 0) (e : E) :
    ∑ s, (∑ u, p u s) * (n s e : ℤ) = 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ ↦ h u e

/-- The stages of the unit. -/
inductive Stage
  | reactor
  | deisobutanizer
  | debutanizer
  deriving DecidableEq, Repr

open Stage

instance : Fintype Stage :=
  ⟨{reactor, deisobutanizer, debutanizer}, fun x ↦ by cases x <;> simp⟩

/-- Net production of each stage, `ξ` the extent of reaction: the columns only split streams. -/
def netProduction (ξ : ℤ) : Stage → Species → ℤ
  | reactor, s => ξ * nu s
  | deisobutanizer, _ => 0
  | debutanizer, _ => 0

/-- The whole unit balances carbon and hydrogen, whatever the extent of reaction. -/
theorem alkylation_unit_balanced (ξ : ℤ) (e : Element) :
    ∑ s, (∑ u, netProduction ξ u s) * (formula s e : ℤ) = 0 :=
  flowsheet_balanced formula (netProduction ξ) (fun u e ↦ by
    cases u
    · simp only [netProduction, mul_assoc, ← Finset.mul_sum, alkylation_balanced, mul_zero]
    all_goals simp [netProduction]) e

/-- **The obstruction, for any attribute that tells the two butanes apart**, such as the stream
the deisobutanizer sends them to: no table keyed injectively by formula carries it. -/
theorem not_exists_formulaTable_of_ne {L α : Type} (comp : L → Species) (f : Species → α)
    (hne : f isobutane ≠ f nButane) (a b : L) (ha : comp a = isobutane)
    (hb : comp b = nButane) :
    ¬ ∃ (T : Type) (row : L → T) (key : T → Element → ℕ) (attr : T → α),
      Function.Injective key ∧ Function.Surjective row ∧
      (∀ l, key (row l) = formula (comp l)) ∧ ∀ l, attr (row l) = f (comp l) := by
  intro hT
  have h := (exists_normalization_iff (fun l ↦ formula (comp l))
    (fun l ↦ f (comp l))).1 hT a b (by simp only [ha, hb, formula_isobutane_eq_nButane])
  exact hne (by simpa only [ha, hb] using h)

/-! ## Exact lumping of a linear system (Wei and Kuo)

For a first-order linear system `c' = A c`, a linear lumping `L` onto the groups gives an exact
lumped system `ĉ' = B ĉ` with `B ∘ L = L ∘ A` exactly when the kernel of `L` is stable by `A`,
and then `B` is unique. Stability of the kernel is the functional dependency again, linearised:
two states with the same groups have velocities with the same groups. -/

/-- **Wei–Kuo.** A linear system has an exact linear lumping by a surjective `L` if and only if
the kernel of `L` is stable by `A`. -/
theorem exists_linear_lumped_iff {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (A : V →ₗ[K] V) (L : V →ₗ[K] W)
    (hL : LinearMap.range L = ⊤) :
    (∃ B : W →ₗ[K] W, B ∘ₗ L = L ∘ₗ A) ↔ ∀ x, L x = 0 → L (A x) = 0 := by
  constructor
  · rintro ⟨B, hB⟩ x hx
    have h := LinearMap.congr_fun hB x
    simp only [LinearMap.comp_apply, hx, map_zero] at h
    exact h.symm
  · intro h
    obtain ⟨g, hg⟩ := L.exists_rightInverse_of_surjective hL
    refine ⟨L ∘ₗ A ∘ₗ g, LinearMap.ext fun x ↦ ?_⟩
    have hgx : L (g (L x)) = L x := LinearMap.congr_fun hg (L x)
    have hk : L (g (L x) - x) = 0 := by rw [map_sub, hgx, sub_self]
    have h' := h _ hk
    rw [map_sub, map_sub, sub_eq_zero] at h'
    simpa only [LinearMap.comp_apply] using h'

/-- The lumped matrix of an exact lumping is unique. -/
theorem linear_lumped_unique {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : V →ₗ[K] V} {L : V →ₗ[K] W}
    (hL : LinearMap.range L = ⊤) {B₁ B₂ : W →ₗ[K] W} (h₁ : B₁ ∘ₗ L = L ∘ₗ A)
    (h₂ : B₂ ∘ₗ L = L ∘ₗ A) : B₁ = B₂ :=
  (LinearMap.cancel_right (LinearMap.range_eq_top.1 hL)).1 (h₁.trans h₂.symm)

end FunctionalDependency.Process
