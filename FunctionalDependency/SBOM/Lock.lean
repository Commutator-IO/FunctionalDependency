/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Manifest → lockfile → SBOM: three lifecycle views of a software package

A software package is described three times, like a product in arXiv:2612.25357v1
(eBOM → mBOM → sBOM):

* the **manifest** (`pyproject.toml`, `package.json`, `Cargo.toml`) states version constraints
  on the direct dependencies: the design view;
* the **lockfile** (`poetry.lock`, `package-lock.json`, `Cargo.lock`) records one resolved
  version and one hash per package: the manufacturing view;
* the **SBOM** of the shipped artefact records what is actually in it: the service view.

## Main results

Versions:
* `SemVer.le`: the precedence of `major.minor.patch` versions (Semantic Versioning 2.0.0,
  clause 11, without pre-release or build metadata); `SemVer.le_trans`, `SemVer.le_total`,
  `SemVer.le_antisymm`: it is a linear order;
* `SemVer.caret_iff`, `SemVer.tilde_iff`: the npm operators `^v` (for `v.major ≥ 1`) and `~v`,
  defined as half-open intervals, are « same major, at least `v` » and « same major and minor, at
  least `v` ». PEP 440's compatible release `~=a.b.c` is the second.

Lockfile:
* `Lock.HashFD`: in a lockfile, name and version determine the hash;
  `Lock.exists_hashTable_iff`: a hash table keyed by (name, version) exists exactly when the FD
  holds. This is the paper's Section 5.2.4 with (name, version) in the role of the material
  designation.

Bridges:
* `LockSatisfies`: every direct dependency of the manifest is locked, and every locked version
  of a direct dependency satisfies its constraint;
* `SbomIncluded`: every package of the SBOM is in the lockfile, with the same hash when the SBOM
  records one;
* `sbom_satisfies_manifest`: the two bridges compose: every direct dependency found in the
  shipped artefact satisfies the designer's constraint;
* `sbom_hash_eq`: under the lockfile FD, two SBOM records of one package with hashes carry the
  same hash.

The resolver that produced the lockfile is not verified, only its output; the parsing of real
files is in a separate script and outside the proofs.
-/

@[expose] public section

namespace FunctionalDependency.SBOM

/-! ## Versions -/

/-- A version `major.minor.patch`, without pre-release or build metadata. -/
structure SemVer where
  /-- Major version. -/
  major : ℕ
  /-- Minor version. -/
  minor : ℕ
  /-- Patch version. -/
  patch : ℕ
  deriving DecidableEq, Repr

namespace SemVer

/-- Precedence: compare major, then minor, then patch. -/
def le (v w : SemVer) : Prop :=
  v.major < w.major ∨
    v.major = w.major ∧ (v.minor < w.minor ∨ v.minor = w.minor ∧ v.patch ≤ w.patch)

/-- Strict precedence. -/
def lt (v w : SemVer) : Prop := ¬ le w v

instance (v w : SemVer) : Decidable (le v w) := by unfold le; infer_instance

instance (v w : SemVer) : Decidable (lt v w) := by unfold lt; infer_instance

theorem le_refl (v : SemVer) : le v v := by unfold le; omega

theorem le_trans {u v w : SemVer} : le u v → le v w → le u w := by unfold le; omega

theorem le_total (v w : SemVer) : le v w ∨ le w v := by unfold le; omega

theorem le_antisymm {v w : SemVer} (h : le v w) (h' : le w v) : v = w := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨d, e, f⟩ := w
  simp only [le] at h h'
  simp only [SemVer.mk.injEq]
  omega

/-- npm's caret range `^v`: from `v` up to the next major version, excluded. -/
def caret (v w : SemVer) : Prop := le v w ∧ lt w ⟨v.major + 1, 0, 0⟩

/-- npm's tilde range `~v`, and PEP 440's `~=v` for three components: from `v` up to the next
minor version, excluded. -/
def tilde (v w : SemVer) : Prop := le v w ∧ lt w ⟨v.major, v.minor + 1, 0⟩

instance (v w : SemVer) : Decidable (caret v w) := by unfold caret; infer_instance

instance (v w : SemVer) : Decidable (tilde v w) := by unfold tilde; infer_instance

/-- `^v` is « same major, at least `v` ». -/
theorem caret_iff (v w : SemVer) : caret v w ↔ le v w ∧ w.major = v.major := by
  dsimp only [caret, lt, le]
  omega

/-- `~v` is « same major and minor, at least `v` ». -/
theorem tilde_iff (v w : SemVer) :
    tilde v w ↔ le v w ∧ w.major = v.major ∧ w.minor = v.minor := by
  dsimp only [tilde, lt, le]
  omega

example : caret ⟨2, 31, 0⟩ ⟨2, 32, 3⟩ := by decide

example : ¬ caret ⟨2, 31, 0⟩ ⟨3, 0, 0⟩ := by decide

end SemVer

/-! ## The lockfile -/

/-- A lockfile entry: a package name, its resolved version and its hash. -/
structure LockEntry (N V H : Type*) where
  /-- Package name. -/
  name : N
  /-- Resolved version. -/
  version : V
  /-- Hash of the resolved artefact. -/
  hash : H

/-- An SBOM record: a package name, a version and, when recorded, a hash. -/
structure SbomEntry (N V H : Type*) where
  /-- Package name. -/
  name : N
  /-- Version. -/
  version : V
  /-- Hash, if the SBOM records one. -/
  hash : Option H

variable {N V H : Type*}

namespace Lock

/-- The functional dependency of a lockfile: name and version determine the hash. -/
def HashFD (L : List (LockEntry N V H)) : Prop :=
  ∀ e ∈ L, ∀ e' ∈ L, e.name = e'.name → e.version = e'.version → e.hash = e'.hash

instance [DecidableEq N] [DecidableEq V] [DecidableEq H] (L : List (LockEntry N V H)) :
    Decidable (HashFD L) := by
  unfold HashFD; infer_instance

/-- A hash table keyed by (name, version) reproduces the lockfile exactly when the FD holds. -/
theorem exists_hashTable_iff [Inhabited H] (L : List (LockEntry N V H)) :
    (∃ h : N → V → H, ∀ e ∈ L, h e.name e.version = e.hash) ↔ HashFD L := by
  classical
  constructor
  · rintro ⟨h, hh⟩ e he e' he' hn hv
    rw [← hh e he, ← hh e' he', hn, hv]
  · intro hfd
    refine ⟨fun n v ↦ if hk : ∃ e ∈ L, e.name = n ∧ e.version = v then
      (Classical.choose hk).hash else default, ?_⟩
    intro e he
    have hk : ∃ e' ∈ L, e'.name = e.name ∧ e'.version = e.version := ⟨e, he, rfl, rfl⟩
    dsimp only
    split
    · next hk' =>
      obtain ⟨hm, hn, hv⟩ := Classical.choose_spec hk'
      exact hfd _ hm e he hn hv
    · next hn => exact absurd hk hn

end Lock

/-! ## The bridges -/

/-- A manifest: the direct dependencies and a version constraint for each. -/
structure Manifest (N V : Type*) where
  /-- The direct dependencies. -/
  direct : List N
  /-- The constraint on the version of a dependency. -/
  req : N → V → Prop

/-- The lockfile satisfies the manifest: every direct dependency is locked, and every locked
version of a direct dependency satisfies its constraint. -/
def LockSatisfies (m : Manifest N V) (L : List (LockEntry N V H)) : Prop :=
  (∀ n ∈ m.direct, ∃ e ∈ L, e.name = n) ∧ ∀ e ∈ L, e.name ∈ m.direct → m.req e.name e.version

/-- The SBOM is included in the lockfile: each record is a locked package, with the locked hash
when it records one. -/
def SbomIncluded (S : List (SbomEntry N V H)) (L : List (LockEntry N V H)) : Prop :=
  ∀ s ∈ S, ∃ e ∈ L, e.name = s.name ∧ e.version = s.version ∧ ∀ h, s.hash = some h → h = e.hash

/-- **The bridges compose.** Every direct dependency found in the shipped artefact satisfies
the constraint of the manifest. -/
theorem sbom_satisfies_manifest {m : Manifest N V} {L : List (LockEntry N V H)}
    {S : List (SbomEntry N V H)} (hL : LockSatisfies m L) (hS : SbomIncluded S L) :
    ∀ s ∈ S, s.name ∈ m.direct → m.req s.name s.version := by
  intro s hs hn
  obtain ⟨e, he, hname, hver, -⟩ := hS s hs
  have key := hL.2 e he (by rw [hname]; exact hn)
  rwa [hname, hver] at key

/-- Under the lockfile FD, two hashed SBOM records of one package carry the same hash. -/
theorem sbom_hash_eq {L : List (LockEntry N V H)} {S : List (SbomEntry N V H)}
    (hfd : Lock.HashFD L) (hS : SbomIncluded S L) {s s' : SbomEntry N V H} (hs : s ∈ S)
    (hs' : s' ∈ S) (hn : s.name = s'.name) (hv : s.version = s'.version) {h h' : H}
    (hh : s.hash = some h) (hh' : s'.hash = some h') : h = h' := by
  obtain ⟨e, he, hen, hev, he_h⟩ := hS s hs
  obtain ⟨e', he', hen', hev', he_h'⟩ := hS s' hs'
  rw [he_h h hh, he_h' h' hh']
  exact hfd e he e' he' (by rw [hen, hen', hn]) (by rw [hev, hev', hv])

end FunctionalDependency.SBOM
