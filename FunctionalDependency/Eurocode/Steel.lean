/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import FunctionalDependency.Eurocode.Basic

/-!
# The Eurocode verification format for steel members in tension and compression

The checks are restated in our own words, with clause numbers only; nothing of the standards'
text or tables is reproduced.

* EN 1990, §6.4 (ultimate limit states, format of verification): the design value of an action
  effect does not exceed the design value of the corresponding resistance, `E_d ≤ R_d`
  (`UlsHolds`).
* EN 1993-1-1, §6.2.3 (tension): the design plastic resistance of the gross cross-section is
  `A f_y / γ_M0`, and the member passes when `N_Ed / N_t,Rd ≤ 1` (`TensionCheck`,
  `tensionCheck_iff_ratio`). The net-section resistance at holes is not modelled.
* EN 1993-1-1, §6.2.4 (compression, cross-section classes 1 to 3): the same expression
  `A f_y / γ_M0` (`compressionResistance`). Buckling (§6.3) is not modelled.

The partial factor `γ_M0` is a parameter: EN 1993-1-1 recommends a value and each national annex
may set its own, so the statements only assume `0 < γ_M0`.

## Main statements

* `tensionCheck_mono`: a larger area or a larger yield strength keeps the check true.
* `bimTensionCheck_flatten`: **property transfer**. The check of a bar in the analytical model
  and the check of the same member in the flattened BIM model are the same statement.
* `BimModel.bimTensionCheck_congr`: under the two functional dependencies, the check of a member
  depends only on its profile and grade names.
* `example_passes`, `example_fails`: a 2000 mm² bar in S355 with `γ_M0 = 1` carries 600 kN and
  not 800 kN.
-/

@[expose] public section

namespace FunctionalDependency.Eurocode

/-- EN 1990 §6.4: the design effect `Ed` does not exceed the design resistance `Rd`. -/
def UlsHolds (Ed Rd : ℝ) : Prop := Ed ≤ Rd

/-- EN 1993-1-1 §6.2.3: design plastic resistance of the gross cross-section in tension,
`A f_y / γ_M0`. -/
noncomputable def tensionResistance (A fy γM0 : ℝ) : ℝ := A * fy / γM0

/-- EN 1993-1-1 §6.2.4: design resistance of a class 1, 2 or 3 cross-section in uniform
compression, `A f_y / γ_M0`. -/
noncomputable def compressionResistance (A fy γM0 : ℝ) : ℝ := A * fy / γM0

/-- The tension check of a member carrying the design axial force `NEd`. -/
def TensionCheck (NEd A fy γM0 : ℝ) : Prop := UlsHolds NEd (tensionResistance A fy γM0)

theorem compressionResistance_eq_tensionResistance (A fy γM0 : ℝ) :
    compressionResistance A fy γM0 = tensionResistance A fy γM0 := rfl

theorem tensionResistance_pos {A fy γM0 : ℝ} (hA : 0 < A) (hfy : 0 < fy) (hγ : 0 < γM0) :
    0 < tensionResistance A fy γM0 :=
  div_pos (mul_pos hA hfy) hγ

/-- The check in the ratio form used in practice, `N_Ed / N_t,Rd ≤ 1`. -/
theorem tensionCheck_iff_ratio {NEd A fy γM0 : ℝ} (hA : 0 < A) (hfy : 0 < fy) (hγ : 0 < γM0) :
    TensionCheck NEd A fy γM0 ↔ NEd / tensionResistance A fy γM0 ≤ 1 :=
  (div_le_one (tensionResistance_pos hA hfy hγ)).symm

/-- A larger area or a larger yield strength keeps the tension check true. -/
theorem tensionCheck_mono {NEd A A' fy fy' γM0 : ℝ} (h : TensionCheck NEd A fy γM0)
    (hA : A ≤ A') (hfy : fy ≤ fy') (hA0 : 0 ≤ A) (hfy0 : 0 ≤ fy) (hγ : 0 < γM0) :
    TensionCheck NEd A' fy' γM0 := by
  have h1 : A * fy ≤ A' * fy := mul_le_mul_of_nonneg_right hA hfy0
  have h2 : A' * fy ≤ A' * fy' := mul_le_mul_of_nonneg_left hfy (hA0.trans hA)
  exact le_trans h (div_le_div_of_nonneg_right (h1.trans h2) hγ.le)

/-- A smaller design force keeps the tension check true. -/
theorem tensionCheck_of_le {NEd NEd' A fy γM0 : ℝ} (h : TensionCheck NEd A fy γM0)
    (hN : NEd' ≤ NEd) : TensionCheck NEd' A fy γM0 :=
  hN.trans h

/-- The tension check of a member of a BIM model, from the properties written on it. -/
def BimModel.bimTensionCheck (M : BimModel) (γM0 : ℝ) (m : M.Member) (NEd : ℝ) : Prop :=
  TensionCheck NEd (M.area m) (M.fy m) γM0

/-- The tension check of a bar of an analytical model, from its section and material. -/
def AnalyticalModel.barTensionCheck (A : AnalyticalModel) (γM0 : ℝ) (b : A.Bar) (NEd : ℝ) :
    Prop :=
  TensionCheck NEd (A.area (A.sec b)) (A.fy (A.mat b)) γM0

/-- **Property transfer.** A bar passes the check in the analytical model exactly when the same
member passes it in the flattened BIM model. -/
theorem bimTensionCheck_flatten (A : AnalyticalModel) (γM0 : ℝ) (b : A.Bar) (NEd : ℝ) :
    A.flatten.bimTensionCheck γM0 b NEd ↔ A.barTensionCheck γM0 b NEd :=
  Iff.rfl

/-- Under the two functional dependencies, two members with the same profile and grade pass or
fail the check together. -/
theorem BimModel.bimTensionCheck_congr {M : BimModel} (hG : M.GradeFD) (hP : M.ProfileFD)
    {m n : M.Member} (hp : M.profile m = M.profile n) (hg : M.grade m = M.grade n)
    (γM0 NEd : ℝ) : M.bimTensionCheck γM0 m NEd ↔ M.bimTensionCheck γM0 n NEd := by
  unfold BimModel.bimTensionCheck
  rw [hP m n hp, (hG m n hg).1]

/-- A 2000 mm² bar in S355 (`f_y = 355` N/mm²) with `γ_M0 = 1` resists 710 000 N, so it carries
a design force of 600 kN. Units: N and mm². -/
theorem example_passes : TensionCheck 600000 2000 355 1 := by
  norm_num [TensionCheck, UlsHolds, tensionResistance]

/-- The same bar does not carry 800 kN. -/
theorem example_fails : ¬ TensionCheck 800000 2000 355 1 := by
  norm_num [TensionCheck, UlsHolds, tensionResistance]

/-- The beam of `twoMemberBim` (5381 mm², S355, `γ_M0 = 1`) carries 1500 kN in tension. -/
theorem twoMemberBim_beam_passes : twoMemberBim.bimTensionCheck 1 true 1500000 := by
  unfold BimModel.bimTensionCheck TensionCheck UlsHolds tensionResistance
  change (1500000 : ℝ) ≤ 5381 * 355 / 1
  norm_num

end FunctionalDependency.Eurocode
