/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.Eurocode.Basic
public import FunctionalDependency.Eurocode.Data.RfemDemo

/-!
# A real IFC file, checked in Lean

`Basic.lean` describes the BIM view of steel members (`BimModel`) and proves that the section
and material tables of an analytical model exist exactly when the profile name determines the
section data and the grade name determines the material data (`BimModel.exists_tables_iff`).
Here the BIM view is read from a public IFC4 file: the example model `Mymodel.ifc` that Dlubal
Software publishes, under the MIT licence, with its RFEM 6 client library, exported from RFEM
6.02 through IfcOpenShell. `scripts/ifc_to_lean.py` parses the STEP text and writes the
materials, profiles, material profiles and bars of the file in `Data/RfemDemo.lean`; every fact
below is checked by the kernel (`decide +kernel`) on these lists.

What the file contains: 39 bars, all `IfcBeamStandardCase` (the 24 that RFEM calls columns
included), each with an `IfcMaterialProfileSetUsage` of one `IfcMaterialProfile`; six profiles
(two `SQ_M1 500`, `HEB 200`, `IPE 200`, `R_M1 500/1000`, `UU 150/75/125/8/6/12/0/0`), each
with its parametric or polyline dimensions and a `CrossSectionArea`; four materials (concrete
C20/25, steel S235, timber C24, aluminium EN AW-3004 H14), each with an `IfcMaterialProperties`
giving the Young modulus, the shear modulus, the density, the thermal expansion coefficient
and, except for the timber, Poisson's ratio; and one surface (`IfcBuildingElementProxy`
`Surface 1`) with a material and no profile.

What it lacks: **no yield strength**. No material carries `f_y` (nor any strength); the grade
appears only in the material's name (`S235 | …`). The yield strength is therefore a parameter
`fy : String → ℝ` of the BIM view, read from the grade name (EN 1993-1-1, §3.2.1, by the
national annex's choice); the file decides the rest.

## Main statements

* `bim`: the bars of the file as a `BimModel`, area in mm², Young modulus in MPa, yield strength
  `fy` of the grade name.
* `bim_profileFD`, `bim_gradeFD`, `bim_exists_tables`: in this file the profile name determines
  the area and the material name the Young modulus, so the section and material tables of an
  analytical model exist, whatever `fy`.
* `profile_eq_of_name_eq`: more than the area, the profile name determines the whole profile
  (entity, dimensions, area): the two `SQ_M1 500` entities of the file are equal.
* `exists_same_profile_ne_grade`: the profile name does not determine the material (`SQ_M1 500`
  in concrete and in timber); sections and materials are two tables, not one.
* `body_profile_eq`: the profile swept by each bar's geometry is the profile of its material
  profile.
* **A real defect**, `incomplete_profiles`, `bars_with_incomplete_profile`: the
  `IfcUShapeProfileDef` `UU 150/75/125/8/6/12/0/0` has no number for its flange width and its
  flange thickness (the file writes `nan.`, which is not a STEP real), and bar 39, the aluminium
  beam, uses it. Its area is given, so the tables still exist, but the section table cannot carry
  the dimensions a buckling or a classification check (EN 1993-1-1, §5.5, §6.3) would need.
* `material_property_names`, `no_yield_strength`: the property names of the materials, none of
  them a strength.
* `rectangle_area`: the rectangle's area is the product of its dimensions.
* Counts: `length_bars` (39), `count_columns` (24), `count_steel` (18), `length_profiles` (6),
  `length_materials` (4), `others_eq` (the surface).
-/

@[expose] public section

namespace FunctionalDependency.Eurocode.RealIfc

open FunctionalDependency.Eurocode.Data.RfemDemo

/-! ### Reading the lists -/

/-- A material row: name, Young modulus in pascals, properties. -/
abbrev MaterialRow := String × Option ℕ × List (String × String)

/-- A profile row: entity type, name, dimensions in micrometres, area in mm². -/
abbrev ProfileRow := String × String × List (Option ℤ) × Option ℕ

/-- A bar row: GlobalId, entity type, Name, Description, material profile, body profile. -/
abbrev BarRow := String × String × String × String × ℕ × Option ℕ

/-- Bar `i`. -/
def bar (i : ℕ) : BarRow := bars.getD i default

/-- The material profile of bar `i`, as indices (material, profile). -/
def matProf (i : ℕ) : ℕ × ℕ := materialProfiles.getD (bar i).2.2.2.2.1 default

/-- The profile of bar `i`. -/
def profileOf (i : ℕ) : ProfileRow := profiles.getD (matProf i).2 default

/-- The material of bar `i`. -/
def materialOf (i : ℕ) : MaterialRow := materials.getD (matProf i).1 default

/-- The profile name of bar `i`. -/
def profileName (i : ℕ) : String := (profileOf i).2.1

/-- The material name of bar `i`, which carries the grade. -/
def gradeName (i : ℕ) : String := (materialOf i).1

/-- The cross-section area of bar `i` in mm² (`0` if the file gave none; it gives one for every
bar, `area_isSome`). -/
def areaMm2 (i : ℕ) : ℕ := (profileOf i).2.2.2.getD 0

/-- The Young modulus of bar `i` in pascals (`0` if the file gave none; it gives one for every
bar, `young_isSome`). -/
def youngPa (i : ℕ) : ℕ := (materialOf i).2.1.getD 0

/-! ### Counts -/

theorem length_bars : bars.length = 39 := by decide +kernel

theorem length_profiles : profiles.length = 6 := by decide +kernel

theorem length_materials : materials.length = 4 := by decide +kernel

theorem length_materialProfiles : materialProfiles.length = 6 := by decide +kernel

/-- Every bar is an `IfcBeamStandardCase`, the columns included. -/
theorem bars_beamStandardCase : ∀ b ∈ bars, b.2.1 = "IfcBeamStandardCase" := by decide +kernel

/-- 24 of the bars are described as columns. -/
theorem count_columns :
    (bars.filter fun b ↦ b.2.2.2.1 = "concrete column" ∨ b.2.2.2.1 = "steel column").length =
      24 := by
  decide +kernel

/-- 18 bars are in steel S235. -/
theorem count_steel :
    ((List.range bars.length).filter fun i ↦
      gradeName i = "S235 | CYS EN 1993-1-1:2009-03").length = 18 := by
  decide +kernel

/-- The only other product with a material is the surface, which has no profile. -/
theorem others_eq :
    others = [("2MrQ3p1jj0YgVu9oWNrv6t", "IfcBuildingElementProxy", "Surface 1", 0)] := by
  decide +kernel

/-- The surface is not a bar. -/
theorem others_not_bar : ∀ o ∈ others, ∀ b ∈ bars, o.1 ≠ b.1 := by decide +kernel

/-! ### What the file says about each bar -/

/-- Every bar has a cross-section area. -/
theorem area_isSome : ∀ i < bars.length, (profileOf i).2.2.2.isSome := by decide +kernel

/-- Every bar has a Young modulus. -/
theorem young_isSome : ∀ i < bars.length, (materialOf i).2.1.isSome := by decide +kernel

/-- The indices of the file are in range. -/
theorem matProf_lt : ∀ i < bars.length,
    (bar i).2.2.2.2.1 < materialProfiles.length ∧ (matProf i).1 < materials.length ∧
      (matProf i).2 < profiles.length := by
  decide +kernel

/-- The profile swept by each bar's body is the profile of its material profile. -/
theorem body_profile_eq : ∀ i < bars.length, (bar i).2.2.2.2.2 = some (matProf i).2 := by
  decide +kernel

/-- **The profile dependency, on the file.** Two bars with the same profile name have the same
area. -/
theorem profileFD_data : ∀ i < bars.length, ∀ j < bars.length,
    profileName i = profileName j → areaMm2 i = areaMm2 j := by
  decide +kernel

/-- **The grade dependency, on the file.** Two bars with the same material name have the same
Young modulus. -/
theorem gradeFD_data : ∀ i < bars.length, ∀ j < bars.length,
    gradeName i = gradeName j → youngPa i = youngPa j := by
  decide +kernel

/-- The profile name determines the whole profile row: entity type, dimensions and area. The
file has two `IfcArbitraryProfileDefWithVoids` named `SQ_M1 500`; they are equal. -/
theorem profile_eq_of_name_eq : ∀ p ∈ profiles, ∀ q ∈ profiles, p.2.1 = q.2.1 → p = q := by
  decide +kernel

/-- The file has two profile entities with the same name. -/
theorem profiles_names_not_nodup : ¬ (profiles.map fun p ↦ p.2.1).Nodup := by decide +kernel

/-- The material names are pairwise different. -/
theorem materials_names_nodup : (materials.map Prod.fst).Nodup := by decide +kernel

/-- The profile name does not determine the material: `SQ_M1 500` is used in concrete (bar 1)
and in timber (bar 37). -/
theorem exists_same_profile_ne_grade :
    ∃ i < bars.length, ∃ j < bars.length, profileName i = profileName j ∧
      gradeName i ≠ gradeName j :=
  ⟨0, by decide +kernel, 36, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### The defect: a profile without its dimensions -/

/-- The profiles with a dimension that is not a number: only the U profile. -/
theorem incomplete_profiles :
    (profiles.filter fun p ↦ none ∈ p.2.2.1) =
      [("IfcUShapeProfileDef", "UU 150/75/125/8/6/12/0/0", [some 150000, none, some 8000, none],
        some 3006)] := by
  decide +kernel

/-- The bars whose profile has a dimension that is not a number: bar 39 (index 38), the
aluminium beam. -/
theorem bars_with_incomplete_profile :
    (List.range bars.length).filter (fun i ↦ none ∈ (profileOf i).2.2.1) = [38] ∧
      (bar 38).2.2.2.1 = "Aluminium beam" := by
  decide +kernel

/-! ### Material properties -/

/-- The property names of the materials, in order. None of them is a strength. -/
theorem material_property_names :
    materials.map (fun m ↦ m.2.2.map Prod.fst) =
      [["Young modulus", "Shear modulus", "Density", "Poisson's ratio",
          "Thermal expansion coefficient"],
        ["Young modulus", "Shear modulus", "Density", "Poisson's ratio",
          "Thermal expansion coefficient"],
        ["Young modulus", "Shear modulus", "Density", "Thermal expansion coefficient"],
        ["Young modulus", "Shear modulus", "Density", "Poisson's ratio",
          "Thermal expansion coefficient"]] := by
  decide +kernel

/-- No material property of the file is a yield strength. -/
theorem no_yield_strength :
    ∀ m ∈ materials, ∀ p ∈ m.2.2, p.1 ≠ "Yield strength" ∧ p.1 ≠ "YieldStress" := by
  decide +kernel

/-- The steel's Young modulus is 210 000 MPa. -/
theorem young_steel : (materials.getD 1 default).1 = "S235 | CYS EN 1993-1-1:2009-03" ∧
    (materials.getD 1 default).2.1 = some 210000000000 := by
  decide +kernel

/-! ### Geometry -/

/-- The rectangle's area, in mm², is the product of its two dimensions, in µm, divided by
`10 ^ 6`. -/
theorem rectangle_area : ∀ p ∈ profiles, p.1 = "IfcRectangleProfileDef" →
    (p.2.2.1.filterMap id).prod = (p.2.2.2.getD 0 : ℤ) * 10 ^ 6 := by
  decide +kernel

/-! ### The BIM view of the file -/

/-- The bars of the file as a `BimModel`: profile and material names as written, area in mm²,
Young modulus in MPa (N/mm²), every bar structural. The file gives no yield strength, so `fy`
is a parameter read from the material name. -/
noncomputable def bim (fy : String → ℝ) : BimModel where
  Member := Fin bars.length
  profile m := profileName m
  grade m := gradeName m
  structural _ := True
  area m := areaMm2 m
  fy m := fy (gradeName m)
  E m := (youngPa m : ℝ) / 10 ^ 6

/-- The profile name determines the area in the BIM view of the file. -/
theorem bim_profileFD (fy : String → ℝ) : (bim fy).ProfileFD :=
  fun (m n : Fin bars.length) h ↦ congrArg (Nat.cast : ℕ → ℝ) (profileFD_data m m.2 n n.2 h)

/-- The material name determines the yield strength and the Young modulus in the BIM view of the
file. -/
theorem bim_gradeFD (fy : String → ℝ) : (bim fy).GradeFD :=
  fun (m n : Fin bars.length) h ↦ ⟨congrArg fy h,
    congrArg (fun k : ℕ ↦ (k : ℝ) / 10 ^ 6) (gradeFD_data m m.2 n n.2 h)⟩

/-- **The tables exist.** By `BimModel.exists_tables_iff`, the bars of the file come from a
material table keyed by name and a section table keyed by profile name, both injective with
every entry used, whatever yield strength is read from the material names. -/
theorem bim_exists_tables (fy : String → ℝ) :
    (∃ (Mt : Type) (matOf : (bim fy).Member → Mt) (matName : Mt → String) (props : Mt → ℝ × ℝ),
        Function.Injective matName ∧ Function.Surjective matOf ∧
        (∀ m, matName (matOf m) = (bim fy).grade m) ∧
        ∀ m, props (matOf m) = ((bim fy).fy m, (bim fy).E m)) ∧
      (∃ (Sc : Type) (secOf : (bim fy).Member → Sc) (secName : Sc → String) (area : Sc → ℝ),
        Function.Injective secName ∧ Function.Surjective secOf ∧
        (∀ m, secName (secOf m) = (bim fy).profile m) ∧ ∀ m, area (secOf m) = (bim fy).area m) :=
  (bim fy).exists_tables_iff.2 ⟨bim_gradeFD fy, bim_profileFD fy⟩

end FunctionalDependency.Eurocode.RealIfc
