/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import FunctionalDependency.SBOM.Vex

/-!
# VEX statements between CycloneDX 1.7 and SPDX 3.0.1

Both formats carry VEX statements, with different vocabularies.

* CycloneDX 1.7 (ECMA-424, 2nd edition): the `analysis` of a vulnerability has a `state` among six
  values (schema definition `impactAnalysisState`), an optional `justification` among nine
  (`impactAnalysisJustification`) and an optional `detail`; the vulnerability may carry a
  `recommendation`. No field of `analysis` is required.
* SPDX 3.0.1, Security profile: four relationship classes `Vex…VulnAssessmentRelationship`, one per
  status, with an optional `justificationType` among five values (`VexJustificationType`). A
  `not_affected` statement is valid only with a justification or an impact statement, and an
  `affected` statement requires an action statement (cardinality 1).

The translation of states below is the encoding of this file: the two `resolved` states go to
`fixed`, and `false_positive` has no image.

Main results:

* `translate_valid_iff`: a CycloneDX analysis translates to a valid SPDX statement exactly when
  its state is not `false_positive`, a `not_affected` state comes with a justification or a detail,
  and an `exploitable` state comes with a recommendation. This is the condition under which
  the translation loses nothing, as the functional dependency is for a table and its key;
* `statusOf_not_injective`: the translation of states forgets the pedigree of a resolution;
* `not_injective_justification`: every translation of the nine CycloneDX justifications into the
  five SPDX ones identifies two of them;
* `statusOf_fromSpdx`: in the other direction the four SPDX statuses translate back without loss.
-/

@[expose] public section

namespace FunctionalDependency.SBOM.VexBridge

open Vex

/-- The six analysis states of CycloneDX 1.7. -/
inductive CdxState
  | resolved
  | resolvedWithPedigree
  | exploitable
  | inTriage
  | falsePositive
  | notAffected
  deriving DecidableEq

/-- The nine justifications of CycloneDX 1.7. -/
inductive CdxJustification
  | codeNotPresent
  | codeNotReachable
  | requiresConfiguration
  | requiresDependency
  | requiresEnvironment
  | protectedByCompiler
  | protectedAtRuntime
  | protectedAtPerimeter
  | protectedByMitigatingControl
  deriving DecidableEq

/-- The five justification types of SPDX 3.0.1. -/
inductive SpdxJustification
  | componentNotPresent
  | vulnerableCodeNotPresent
  | vulnerableCodeCannotBeControlledByAdversary
  | vulnerableCodeNotInExecutePath
  | inlineMitigationsAlreadyExist
  deriving DecidableEq

/-- The fragment of a CycloneDX vulnerability used here: its analysis and its recommendation. -/
structure CdxAnalysis where
  /-- The analysis state. -/
  state : CdxState
  /-- The justification, if any. -/
  justification : Option CdxJustification
  /-- The free-text detail of the analysis, if any. -/
  detail : Option String
  /-- The recommendation of the vulnerability, if any. -/
  recommendation : Option String

/-- The fragment of an SPDX 3.0.1 VEX relationship used here. -/
structure SpdxVex where
  /-- The status, given by the relationship class. -/
  status : Status
  /-- The justification type, if any. -/
  justification : Option SpdxJustification
  /-- The impact statement, if any. -/
  impactStatement : Option String
  /-- The action statement, if any. -/
  actionStatement : Option String

/-- Validity of an SPDX VEX statement: `not_affected` needs a justification or an impact
statement, `affected` needs an action statement. -/
def SpdxVex.Valid (v : SpdxVex) : Prop :=
  (v.status = .notAffected → v.justification ≠ none ∨ v.impactStatement ≠ none) ∧
    (v.status = .affected → v.actionStatement ≠ none)

/-- The translation of states: the encoding of this file. -/
def statusOf : CdxState → Option Status
  | .resolved => some .fixed
  | .resolvedWithPedigree => some .fixed
  | .exploitable => some .affected
  | .inTriage => some .underInvestigation
  | .falsePositive => none
  | .notAffected => some .notAffected

/-- The translation of an analysis, given a translation `j` of justifications. -/
def translate (j : CdxJustification → SpdxJustification) (a : CdxAnalysis) : Option SpdxVex :=
  (statusOf a.state).map fun st ↦ ⟨st, a.justification.map j, a.detail, a.recommendation⟩

/-- The restoring condition on the CycloneDX side. -/
def Translatable (a : CdxAnalysis) : Prop :=
  a.state ≠ .falsePositive ∧
    (a.state = .notAffected → a.justification ≠ none ∨ a.detail ≠ none) ∧
    (a.state = .exploitable → a.recommendation ≠ none)

/-- **The restoring condition.** Whatever the translation of justifications, an analysis
translates to a valid SPDX statement exactly when it is translatable. -/
theorem translate_valid_iff (j : CdxJustification → SpdxJustification) (a : CdxAnalysis) :
    (∃ v, translate j a = some v ∧ v.Valid) ↔ Translatable a := by
  obtain ⟨st, js, det, rec⟩ := a
  cases st <;> simp [translate, statusOf, SpdxVex.Valid, Translatable]

/-- **The pedigree of a resolution is lost.** -/
theorem statusOf_not_injective : ¬ Function.Injective statusOf := fun h ↦
  absurd (h (a₁ := .resolved) (a₂ := .resolvedWithPedigree) rfl) (by decide)

/-- The nine CycloneDX justifications, listed. -/
def cdxJustifications : Fin 9 → CdxJustification :=
  ![.codeNotPresent, .codeNotReachable, .requiresConfiguration, .requiresDependency,
    .requiresEnvironment, .protectedByCompiler, .protectedAtRuntime, .protectedAtPerimeter,
    .protectedByMitigatingControl]

/-- The five SPDX justification types, numbered. -/
def spdxIndex : SpdxJustification → Fin 5
  | .componentNotPresent => 0
  | .vulnerableCodeNotPresent => 1
  | .vulnerableCodeCannotBeControlledByAdversary => 2
  | .vulnerableCodeNotInExecutePath => 3
  | .inlineMitigationsAlreadyExist => 4

theorem cdxJustifications_injective : Function.Injective cdxJustifications := by
  decide

theorem spdxIndex_injective : Function.Injective spdxIndex := by
  intro a b
  cases a <;> cases b <;> decide

/-- **Justifications are lost.** Nine values do not inject into five. -/
theorem not_injective_justification (j : CdxJustification → SpdxJustification) :
    ¬ Function.Injective j := fun hj ↦ by
  have := Fintype.card_le_of_injective _
    (spdxIndex_injective.comp (hj.comp cdxJustifications_injective))
  simp at this

/-- The translation of statuses from SPDX to CycloneDX. -/
def fromSpdx : Status → CdxState
  | .notAffected => .notAffected
  | .affected => .exploitable
  | .fixed => .resolved
  | .underInvestigation => .inTriage

/-- **No loss from SPDX.** -/
theorem statusOf_fromSpdx (s : Status) : statusOf (fromSpdx s) = some s := by
  cases s <;> rfl

end FunctionalDependency.SBOM.VexBridge
