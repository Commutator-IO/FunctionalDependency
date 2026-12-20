# Eurocodes: a BIM ↔ analytical bridge for steel members

Two views of the same steel members, and when properties pass from one to the other without
loss, with the Eurocodes as the standard.

## The two views

| View | Typical source | Lean |
|---|---|---|
| BIM: physical members, profile name, grade name, structural flag, properties written on each member | a Revit model exported to IFC | `BimModel` |
| Analytical: bars pointing to a section table (area) and a material table (`f_y`, `E`), names as keys | a structural analysis model (e.g. Robot) | `AnalyticalModel` |

Flattening (`AnalyticalModel.flatten`) writes the section and material properties on each bar.
Two functional dependencies are at work: grade ↦ (`f_y`, `E`) and profile ↦ `A`.

## Status

| Statement | Lean (`FunctionalDependency.Eurocode`) | Status |
|---|---|---|
| Flattening satisfies both functional dependencies | `AnalyticalModel.gradeFD_flatten`, `AnalyticalModel.profileFD_flatten` | proved |
| Tables exist iff grade determines `f_y`, `E` and profile determines `A` | `BimModel.exists_tables_iff` | proved |
| Non-structural members have no analytical counterpart | `BimModel.not_surjective_structural`, `twoMemberBim_not_surjective`, `not_exists_flatten_twoMemberBim` | proved |
| EN 1990 §6.4, `E_d ≤ R_d` | `UlsHolds` | definition |
| EN 1993-1-1 §6.2.3, tension, `N_t,Rd = A f_y / γ_M0`, ratio form | `tensionResistance`, `TensionCheck`, `tensionCheck_iff_ratio` | proved |
| EN 1993-1-1 §6.2.4, compression, classes 1–3 | `compressionResistance` | definition |
| Larger `A` or `f_y`, or smaller `N_Ed`, keeps the check | `tensionCheck_mono`, `tensionCheck_of_le` | proved |
| Property transfer analytical ↔ BIM | `bimTensionCheck_flatten`, `BimModel.bimTensionCheck_congr` | proved |
| Numerical example: 2000 mm², S355, `γ_M0 = 1`: 600 kN passes, 800 kN fails | `example_passes`, `example_fails`, `twoMemberBim_beam_passes` | proved |

The clauses are cited by number and restated in our own words. The Eurocode texts are
copyrighted (CEN; AFNOR in France) and nothing of them is reproduced.

## A concrete example: a steel portal frame

`FunctionalDependency/Eurocode/PortalFrame.lean`: two columns and a beam, IPE 300 in S355, and a
cladding panel. Nominal data, cited by name: the IPE 300 area `A = 5381` mm² from public section
catalogues, `f_y = 355` N/mm² for thicknesses up to 40 mm (EN 10025-2), `E = 210000` N/mm²
(EN 1993-1-1 §3.2.6).

| Statement | Lean (`FunctionalDependency.Eurocode.PortalFrame`) |
|---|---|
| Both functional dependencies hold | `portalBim_gradeFD`, `portalBim_profileFD` |
| Section and material tables exist | `portalBim_exists_tables` |
| Each bar is a structural BIM member with the same properties | `portalAnalytical_flatten_eq` |
| The cladding panel is the obstruction | `portalBim_not_surjective_structural` |
| Column, §6.2.4, `γ_M0 = 1.0`: 1200 kN passes (`A f_y` ≈ 1910 kN), 2000 kN fails | `column_compression_passes`, `column_compression_fails`, `column_compression_passes_bim` |
| Beam, §6.2.3, `γ_M0 = 1.0`: 1500 kN in tension passes, in both views | `beam_tension_passes`, `beam_tension_passes_bim` |

Buckling (§6.3) is not checked: the column checks are cross-section checks only, and buckling
would govern a real column of this frame.

## A real IFC file

`FunctionalDependency/Eurocode/RealIfc.lean` (PR #11): the BIM view read from a public IFC4 file,
the example model `examples/ExampleFiles/Mymodel.ifc` that Dlubal Software publishes with its
RFEM 6 client library (github.com/dlubal-software/Dlubal_CSharp_Client, commit `63fc4e3`, MIT
licence, SHA-256 `bfe721d1…`). It is an RFEM 6.02 demonstration model, not a building.
`scripts/ifc_to_lean.py` (standard library only) parses the STEP text into
`Data/RfemDemo.lean`; only the extracted data are committed, not the IFC file. Every statement
below is checked by the kernel (`decide +kernel`) on these lists, except the last three.

| Statement | Lean (`FunctionalDependency.Eurocode.RealIfc`) |
|---|---|
| 39 bars (all `IfcBeamStandardCase`), 6 profiles, 4 materials, 6 material profiles | `length_bars`, `length_profiles`, `length_materials`, `length_materialProfiles`, `bars_beamStandardCase` |
| 24 bars described as columns, 18 bars in S235 | `count_columns`, `count_steel` |
| Every bar has an area and a Young modulus | `area_isSome`, `young_isSome` |
| The profile name determines the area, the material name determines `E` | `profileFD_data`, `gradeFD_data` |
| Two profile entities share the name `SQ_M1 500`, and they are equal | `profiles_names_not_nodup`, `profile_eq_of_name_eq` |
| One profile is used in both concrete and timber | `exists_same_profile_ne_grade` |
| No material carries a yield strength: `f_y` must be read from the grade name | `material_property_names`, `no_yield_strength` |
| **Defect**: the channel `UU 150/75/125/8/6/12/0/0` writes `nan.` for its flange width and flange thickness; bar 39, the aluminium beam, uses it | `incomplete_profiles`, `bars_with_incomplete_profile` |
| The 39 bars as a `BimModel`, for any `f_y` read from the grade name; both dependencies hold and the analytical tables exist | `bim`, `bim_profileFD`, `bim_gradeFD`, `bim_exists_tables` |

The area of the defective profile (3006 mm²) is given, so the tables exist; but a section table
built from this file cannot carry the dimensions that classification (§5.5) or buckling (§6.3)
would need for bar 39. The parsing script is outside the proof.

## Not covered

- Net-section resistance at bolt holes (§6.2.3, the second resistance) and bending, shear and
  their interaction (§6.2.5–6.2.10).
- Buckling (§6.3) and cross-section classification (§5.5); the compression resistance is stated
  for classes 1 to 3 without checking the class.
- National annexes. `γ_M0` is a parameter with `0 < γ_M0`; the value an annex fixes is not built
  in.
- Load combinations of EN 1990 (§6.4.3) that produce `N_Ed`.
- Autodesk software. No Revit or Robot integration was built or tested. One IFC export has been
  read (below); a Robot model would feed `AnalyticalModel`: bars, the section and material
  tables. The theorems say what a translation between the two views must preserve and when it
  can exist.
