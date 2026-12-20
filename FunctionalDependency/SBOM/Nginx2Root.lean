/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# What a bill of materials decides about CVE-2026-123007 (NGINX2Root)

CVE-2026-123007, "Memory corruption in HTTP/2 flow control", is the main flaw of the group
disclosed as NGINX2Root in November 2026. The nginx security advisories list the releases
1.9.5–1.31.8 as vulnerable and 1.31.9+, 1.30.7+ as not vulnerable; the disclosure states that
the flaw needs HTTP/2 enabled, and warns that distribution packages may carry a backported fix
that the version string does not show. The image `nginx:1.27.3` of `SBOM/Requests.lean` is in
the vulnerable range.

A bill of materials records name and version. The statements below say what it decides:

* `vulnerable_1_27_3`, `not_vulnerable_1_31_9`, `not_vulnerable_1_30_7`: the listed range;
* `not_exists_decider_version`: the version alone does not decide exposure, since HTTP/2 may be
  off;
* `not_exists_decider_version_http2`: version and HTTP/2 together still do not, since a
  distribution may have backported the fix;
* `exists_decider_full`: version, HTTP/2 and patch status together do;
* `not_exposed_of_not_vulnerable`: a release outside the range is not exposed whatever the
  configuration, so a `not_affected` statement may rest on the bill alone in that case only.

The model is the advisory's precondition, nothing more: nothing here is a statement about the
code of nginx.
-/

@[expose] public section

namespace FunctionalDependency.SBOM.Nginx2Root

/-- An nginx release number `major.minor.patch`. -/
structure Version where
  /-- Major number. -/
  major : ℕ
  /-- Minor number. -/
  minor : ℕ
  /-- Patch number. -/
  patch : ℕ
  deriving DecidableEq

/-- The lexicographic order on pairs of naturals, as a Boolean. -/
def lePair (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 ≤ b.2))

/-- The releases listed as vulnerable to CVE-2026-123007: `1.9.5`–`1.31.8`, except the fixed
stable releases `1.30.7` and later. -/
def vulnerable (v : Version) : Bool :=
  decide (v.major = 1) && lePair (9, 5) (v.minor, v.patch) && lePair (v.minor, v.patch) (31, 8)
    && !(decide (v.minor = 30) && decide (7 ≤ v.patch))

/-- A running nginx. -/
structure Deployment where
  /-- The release, as a bill of materials records it. -/
  version : Version
  /-- Whether HTTP/2 is enabled. -/
  http2 : Bool
  /-- Whether the package carries a fix backported by a distribution. -/
  backported : Bool

/-- The precondition of CVE-2026-123007: a vulnerable release, unpatched, with HTTP/2 on. -/
def Exposed (d : Deployment) : Prop :=
  vulnerable d.version = true ∧ d.http2 = true ∧ d.backported = false

instance (d : Deployment) : Decidable (Exposed d) := by
  unfold Exposed
  infer_instance

theorem vulnerable_1_27_3 : vulnerable ⟨1, 27, 3⟩ = true := by decide

theorem not_vulnerable_1_31_9 : vulnerable ⟨1, 31, 9⟩ = false := by decide

theorem not_vulnerable_1_30_7 : vulnerable ⟨1, 30, 7⟩ = false := by decide

theorem vulnerable_1_30_6 : vulnerable ⟨1, 30, 6⟩ = true := by decide

/-- The version alone does not decide exposure. -/
theorem not_exists_decider_version :
    ¬ ∃ dec : Version → Bool, ∀ d : Deployment, dec d.version = true ↔ Exposed d := by
  rintro ⟨dec, h⟩
  have h₁ := (h ⟨⟨1, 27, 3⟩, true, false⟩).2 ⟨vulnerable_1_27_3, rfl, rfl⟩
  have h₂ := (h ⟨⟨1, 27, 3⟩, false, false⟩).1 h₁
  exact Bool.false_ne_true h₂.2.1

/-- Version and HTTP/2 together do not decide exposure: the fix may be backported. -/
theorem not_exists_decider_version_http2 :
    ¬ ∃ dec : Version → Bool → Bool,
      ∀ d : Deployment, dec d.version d.http2 = true ↔ Exposed d := by
  rintro ⟨dec, h⟩
  have h₁ := (h ⟨⟨1, 27, 3⟩, true, false⟩).2 ⟨vulnerable_1_27_3, rfl, rfl⟩
  have h₂ := (h ⟨⟨1, 27, 3⟩, true, true⟩).1 h₁
  exact Bool.false_ne_true h₂.2.2.symm

/-- Version, HTTP/2 and patch status together decide exposure. -/
theorem exists_decider_full :
    ∃ dec : Version → Bool → Bool → Bool,
      ∀ d : Deployment, dec d.version d.http2 d.backported = true ↔ Exposed d :=
  ⟨fun v h b ↦ vulnerable v && h && !b, fun d ↦ by
    simp only [Exposed, Bool.and_eq_true, Bool.not_eq_true']
    tauto⟩

/-- A release outside the range is not exposed, whatever the configuration. -/
theorem not_exposed_of_not_vulnerable {d : Deployment} (h : vulnerable d.version = false) :
    ¬ Exposed d := fun he ↦ by simp [he.1] at h

theorem not_exposed_1_31_9 (http2 backported : Bool) :
    ¬ Exposed ⟨⟨1, 31, 9⟩, http2, backported⟩ :=
  not_exposed_of_not_vulnerable not_vulnerable_1_31_9

end FunctionalDependency.SBOM.Nginx2Root
