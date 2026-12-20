/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Component proofs, SBOM entries and VEX statements

A proof about a software component applies to some artefacts (a target, a configuration) and
covers some classes of faults. An SBOM entry records some attributes of the artefact it lists,
and a VEX statement says whether a product is affected by a fault, possibly citing a proof.

* `exists_decider_iff`: an SBOM entry decides whether a proof applies, through its recorded
  attributes alone, exactly when artefacts with the same record agree on applicability. This
  is a functional dependency again, with a predicate as the dependent attribute.
* `not_exists_decider_nameVersion`: for a proof about one target and one configuration (the
  shape of the 2026 OpenSSL TLS 1.3 client proof, compiled to WebAssembly in a fixed
  configuration), an entry recording only name and version cannot decide it, whatever the
  version.
* `exists_decider_full`: recording target and configuration as well is enough.
* `VexStatement.not_affected_of_admissible`: a `not_affected` statement whose cited proof is
  sound, applies to the artefact and covers the fault is true.
* `not_admissible_timing`: citing a functional-correctness proof for a timing fault is not
  admissible.

The model is schematic: nothing here is a statement about OpenSSL itself.
-/

@[expose] public section

namespace FunctionalDependency.SBOM.Vex

/-- Compilation targets, as far as a proof distinguishes them. -/
inductive Target
  | wasm32
  | native
  deriving DecidableEq

/-- Configurations, as far as a proof distinguishes them. -/
inductive Config
  | fixed
  | other
  deriving DecidableEq

/-- An artefact as a component proof sees it. -/
structure Artefact where
  /-- Package name. -/
  name : String
  /-- Release version. -/
  version : String
  /-- Compilation target. -/
  target : Target
  /-- Build and run configuration. -/
  config : Config

/-- A component proof: the artefacts it applies to and the fault classes it covers. -/
structure ComponentProof (Fault : Type) where
  /-- The artefacts the proof is about. -/
  applies : Artefact → Prop
  /-- The fault classes the proof excludes. -/
  covers : Fault → Prop

/-- A proof is sound for a relation `affected` when no artefact it applies to has a fault it
covers. -/
def ComponentProof.Sound {Fault : Type} (P : ComponentProof Fault)
    (affected : Artefact → Fault → Prop) : Prop :=
  ∀ a f, P.applies a → P.covers f → ¬ affected a f

/-- **Deciding applicability from a record.** A function of the recorded attributes decides
whether the proof applies exactly when artefacts with the same record agree on it. -/
theorem exists_decider_iff {R : Type} (rec : Artefact → R) (applies : Artefact → Prop) :
    (∃ d : R → Prop, ∀ a, applies a ↔ d (rec a)) ↔
      ∀ a b, rec a = rec b → (applies a ↔ applies b) := by
  constructor
  · rintro ⟨d, hd⟩ a b hab
    rw [hd a, hd b, hab]
  · intro h
    refine ⟨fun r ↦ ∃ b, rec b = r ∧ applies b, fun a ↦ ⟨fun ha ↦ ⟨a, rfl, ha⟩, ?_⟩⟩
    rintro ⟨b, hb, hap⟩
    exact (h b a hb).1 hap

/-- A proof about the WebAssembly build in the fixed configuration. -/
def wasmProof {Fault : Type} (covers : Fault → Prop) : ComponentProof Fault where
  applies a := a.target = .wasm32 ∧ a.config = .fixed
  covers := covers

/-- **Name and version do not decide.** Whatever the release, a WebAssembly build and a native
build share name and version but not the proof. -/
theorem not_exists_decider_nameVersion {Fault : Type} (covers : Fault → Prop) :
    ¬ ∃ d : String × String → Prop,
      ∀ a, (wasmProof covers).applies a ↔ d (a.name, a.version) := by
  rw [exists_decider_iff (fun a ↦ (a.name, a.version))]
  intro h
  have := (h ⟨"openssl", "", .wasm32, .fixed⟩ ⟨"openssl", "", .native, .fixed⟩ rfl).1
    ⟨rfl, rfl⟩
  exact absurd this.1 (by decide)

/-- **Recording target and configuration decides.** -/
theorem exists_decider_full {Fault : Type} (covers : Fault → Prop) :
    ∃ d : String × String × Target × Config → Prop,
      ∀ a, (wasmProof covers).applies a ↔ d (a.name, a.version, a.target, a.config) :=
  ⟨fun r ↦ r.2.2.1 = .wasm32 ∧ r.2.2.2 = .fixed, fun _ ↦ Iff.rfl⟩

/-- The four statuses of a VEX statement. -/
inductive Status
  | notAffected
  | affected
  | fixed
  | underInvestigation

/-- A VEX statement about one artefact and one fault, with an optional cited proof. -/
structure VexStatement (Fault : Type) where
  /-- The artefact the statement is about. -/
  artefact : Artefact
  /-- The fault the statement is about. -/
  fault : Fault
  /-- The declared status. -/
  status : Status
  /-- The proof cited as justification, if any. -/
  justification : Option (ComponentProof Fault)

/-- A justification is admissible when the cited proof applies to the artefact and covers the
fault. -/
def VexStatement.Admissible {Fault : Type} (s : VexStatement Fault) : Prop :=
  ∀ P, s.justification = some P → P.applies s.artefact ∧ P.covers s.fault

/-- **Soundness of citing a proof.** A `not_affected` statement justified by a sound proof, with an
admissible justification, is true. -/
theorem VexStatement.not_affected_of_admissible {Fault : Type} {affected : Artefact → Fault → Prop}
    (s : VexStatement Fault) (P : ComponentProof Fault) (hP : P.Sound affected)
    (hj : s.justification = some P) (hs : s.Admissible) :
    ¬ affected s.artefact s.fault :=
  hP _ _ (hs P hj).1 (hs P hj).2

/-- Fault classes, coarsely: functional faults and timing side channels. -/
inductive FaultClass
  | functional
  | timing
  deriving DecidableEq

/-- **A functional-correctness proof does not justify a timing statement.** -/
theorem not_admissible_timing (a : Artefact) (st : Status) :
    ¬ (VexStatement.mk a .timing st
        (some (wasmProof (· = FaultClass.functional)))).Admissible := by
  intro h
  exact FaultClass.noConfusion ((h _ rfl).2 : FaultClass.timing = FaultClass.functional)

end FunctionalDependency.SBOM.Vex
