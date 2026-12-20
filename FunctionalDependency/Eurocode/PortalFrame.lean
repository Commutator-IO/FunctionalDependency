/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import FunctionalDependency.Eurocode.Steel

/-!
# A steel portal frame in both views

Two columns and one beam, all IPE 300 in steel grade S355, and one cladding panel.

The data are nominal values, cited by name and not copied from any table: the cross-section area
of an IPE 300, `A = 5381` mm², as given in public section catalogues for European I-sections,
and for S355 the nominal yield strength `f_y = 355` N/mm² for thicknesses up to 40 mm
(EN 10025-2), with `E = 210000` N/mm² (EN 1993-1-1, §3.2.6). Units are N and mm.

* In the BIM view (`portalBim`) the cladding panel is a member like the others, flagged
  non-structural; in the analytical view (`portalAnalytical`) only the three bars exist.
* The functional dependencies hold (`portalBim_gradeFD`, `portalBim_profileFD`), so the BIM
  properties come from a section table and a material table (`portalBim_exists_tables`).
* The structural members are the bars of the analytical model, with the same properties
  (`portalAnalytical_flatten_eq`); the cladding is the obstruction
  (`portalBim_not_surjective_structural`).
* Cross-section checks with `γ_M0 = 1.0` (EN 1993-1-1 §6.2.4 and §6.2.3): a column carries a
  design compression of 1200 kN, since `A f_y = 5381 · 355` N ≈ 1910 kN, and not 2000 kN; the
  beam carries 1500 kN in tension. Each check is transferred to the BIM member.

Buckling of the columns (EN 1993-1-1 §6.3) is **not** checked: the compression check below is a
cross-section check only, and a real column of this frame would be governed by buckling.
-/

@[expose] public section

namespace FunctionalDependency.Eurocode.PortalFrame

/-- The elements of the portal frame. -/
inductive PortalElement
  /-- The left column. -/
  | leftColumn
  /-- The right column. -/
  | rightColumn
  /-- The beam. -/
  | beam
  /-- A cladding panel, not part of the load-bearing structure. -/
  | cladding
  deriving DecidableEq

open PortalElement

/-- Profile name of an element. -/
def profileOf : PortalElement → String
  | cladding => "sandwich panel"
  | _ => "IPE 300"

/-- Grade name of an element. -/
def gradeOf : PortalElement → String
  | cladding => "panel"
  | _ => "S355"

/-- Cross-section area of an element, in mm². -/
noncomputable def areaOf : PortalElement → ℝ
  | cladding => 0
  | _ => 5381

/-- Yield strength of an element, in N/mm². -/
noncomputable def fyOf : PortalElement → ℝ
  | cladding => 0
  | _ => 355

/-- Elastic modulus of an element, in N/mm². -/
noncomputable def eOf : PortalElement → ℝ
  | cladding => 0
  | _ => 210000

/-- The BIM view of the portal frame. -/
noncomputable def portalBim : BimModel where
  Member := PortalElement
  profile := profileOf
  grade := gradeOf
  structural e := e ≠ cladding
  area := areaOf
  fy := fyOf
  E := eOf

/-- The bars of the analytical model: the elements other than the cladding. -/
abbrev PortalBar : Type := {e : PortalElement // e ≠ cladding}

/-- The analytical view: three bars, one section (IPE 300), one material (S355). -/
noncomputable def portalAnalytical : AnalyticalModel where
  Bar := PortalBar
  Section := Unit
  Material := Unit
  sec _ := ()
  mat _ := ()
  secName _ := "IPE 300"
  area _ := 5381
  matName _ := "S355"
  fy _ := 355
  E _ := 210000
  secName_injective _ _ _ := rfl
  matName_injective _ _ _ := rfl
  sec_surjective _ := ⟨⟨beam, by decide⟩, rfl⟩
  mat_surjective _ := ⟨⟨beam, by decide⟩, rfl⟩

theorem portalBim_gradeFD : portalBim.GradeFD := by
  intro (m : PortalElement) (n : PortalElement) h
  change gradeOf m = gradeOf n at h
  change fyOf m = fyOf n ∧ eOf m = eOf n
  cases m <;> cases n <;> simp_all [gradeOf, fyOf, eOf]

theorem portalBim_profileFD : portalBim.ProfileFD := by
  intro (m : PortalElement) (n : PortalElement) h
  change profileOf m = profileOf n at h
  change areaOf m = areaOf n
  cases m <;> cases n <;> simp_all [profileOf, areaOf]

/-- The BIM properties of the frame come from a section table and a material table. -/
theorem portalBim_exists_tables :
    (∃ (Mt : Type) (matOf : portalBim.Member → Mt) (matName : Mt → String)
        (props : Mt → ℝ × ℝ),
        Function.Injective matName ∧ Function.Surjective matOf ∧
        (∀ m, matName (matOf m) = portalBim.grade m) ∧
        ∀ m, props (matOf m) = (portalBim.fy m, portalBim.E m)) ∧
      (∃ (Sc : Type) (secOf : portalBim.Member → Sc) (secName : Sc → String)
        (area : Sc → ℝ),
        Function.Injective secName ∧ Function.Surjective secOf ∧
        (∀ m, secName (secOf m) = portalBim.profile m) ∧
        ∀ m, area (secOf m) = portalBim.area m) :=
  portalBim.exists_tables_iff.2 ⟨portalBim_gradeFD, portalBim_profileFD⟩

/-- Each bar of the analytical model is a structural member of the BIM model with the same
profile, grade, area, yield strength and elastic modulus. -/
theorem portalAnalytical_flatten_eq (b : portalAnalytical.Bar) :
    portalBim.structural b.1 ∧
      portalAnalytical.flatten.profile b = portalBim.profile b.1 ∧
      portalAnalytical.flatten.grade b = portalBim.grade b.1 ∧
      portalAnalytical.flatten.area b = portalBim.area b.1 ∧
      portalAnalytical.flatten.fy b = portalBim.fy b.1 ∧
      portalAnalytical.flatten.E b = portalBim.E b.1 := by
  obtain ⟨e, he⟩ := b
  refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
  · change "IPE 300" = profileOf e
    cases e <;> first | rfl | exact absurd rfl he
  · change "S355" = gradeOf e
    cases e <;> first | rfl | exact absurd rfl he
  · change (5381 : ℝ) = areaOf e
    cases e <;> first | rfl | exact absurd rfl he
  · change (355 : ℝ) = fyOf e
    cases e <;> first | rfl | exact absurd rfl he
  · change (210000 : ℝ) = eOf e
    cases e <;> first | rfl | exact absurd rfl he

/-- **The obstruction.** The cladding panel has no analytical counterpart. -/
theorem portalBim_not_surjective_structural :
    ¬ Function.Surjective
      (Subtype.val : {m // portalBim.structural m} → portalBim.Member) :=
  portalBim.not_surjective_structural ⟨cladding, fun h ↦ h rfl⟩

/-- The left column as a bar. -/
def leftColumnBar : portalAnalytical.Bar := ⟨leftColumn, by decide⟩

/-- The beam as a bar. -/
def beamBar : portalAnalytical.Bar := ⟨beam, by decide⟩

/-- EN 1993-1-1 §6.2.4 with `γ_M0 = 1.0`: the left column bar resists a design compression of
1200 kN (cross-section only). -/
theorem column_compression_passes :
    UlsHolds 1200000 (compressionResistance (portalAnalytical.area (portalAnalytical.sec
      leftColumnBar)) (portalAnalytical.fy (portalAnalytical.mat leftColumnBar)) 1) := by
  unfold UlsHolds compressionResistance
  change (1200000 : ℝ) ≤ 5381 * 355 / 1
  norm_num

/-- The same cross-section does not resist 2000 kN. -/
theorem column_compression_fails :
    ¬ UlsHolds 2000000 (compressionResistance (portalAnalytical.area (portalAnalytical.sec
      leftColumnBar)) (portalAnalytical.fy (portalAnalytical.mat leftColumnBar)) 1) := by
  unfold UlsHolds compressionResistance
  change ¬ (2000000 : ℝ) ≤ 5381 * 355 / 1
  norm_num

/-- The compression check transferred to the BIM member. -/
theorem column_compression_passes_bim :
    UlsHolds 1200000
      (compressionResistance (portalBim.area leftColumn) (portalBim.fy leftColumn) 1) := by
  unfold UlsHolds compressionResistance
  change (1200000 : ℝ) ≤ 5381 * 355 / 1
  norm_num

/-- EN 1993-1-1 §6.2.3 with `γ_M0 = 1.0`: the beam bar carries 1500 kN in tension. -/
theorem beam_tension_passes : portalAnalytical.barTensionCheck 1 beamBar 1500000 := by
  unfold AnalyticalModel.barTensionCheck TensionCheck UlsHolds tensionResistance
  change (1500000 : ℝ) ≤ 5381 * 355 / 1
  norm_num

/-- The tension check transferred, through the flattening, to the BIM member. -/
theorem beam_tension_passes_bim : portalBim.bimTensionCheck 1 beam 1500000 :=
  (bimTensionCheck_flatten portalAnalytical 1 beamBar 1500000).2 beam_tension_passes

end FunctionalDependency.Eurocode.PortalFrame
