module

public import CQL.Core.Assessment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative entropy of choices with zeros

December 24, §5.1, lines 1774–1801, physical pp. 40–41. The scalar argument is the audited
example in `Audit/M00/registry-reviews/ConjugacyEntropy.Scalar.lean`,
at the frozen source-reading base 7ba6d9dbcc13874f78e8e0b064668b356210cd8d.
-/

@[expose] public section
noncomputable section

namespace CQL.LogitEntropy

variable {S : Type*} [DecidableEq S] {w : Finset S} {p q : S → ℝ}

/-- The whole closed simplex. As in `CQL.Feasible`, unavailable coordinates
are fixed at zero so uniqueness is equality of functions on the full type. -/
def Row (w : Finset S) (p : S → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ (∀ s ∉ w, p s = 0) ∧ ∑ s ∈ w, p s = 1

theorem logit_row (hw : w.Nonempty) (β : Sensitivity) (v : Valuation S) :
    Row w (logit β v w) :=
  ⟨logit_nonneg β v w, fun _ hs => logit_of_notMem β v hs, sum_logit β v hw⟩

theorem scalar (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) + q - p ∧
      (p * Real.log (p / q) + q - p = 0 ↔ p = q) := by
  by_cases hp0 : p = 0
  · subst p
    simp [hq.le, hq.ne', hq.ne]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  by_cases heq : p = q
  · subst p
    simp [hq.ne']
  have hr : q / p ≠ 1 := by
    intro h
    apply heq
    have := (div_eq_iff hp'.ne').mp h
    simpa using this.symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp') hr
  have hrec : Real.log (q / p) = -Real.log (p / q) := by
    rw [Real.log_div hq.ne' hp'.ne', Real.log_div hp'.ne' hq.ne']
    ring
  rw [hrec] at hlog
  have hm := mul_lt_mul_of_pos_left hlog hp'
  have hmul : p * (q / p - 1) = q - p := by
    field_simp
  rw [hmul] at hm
  have hpos : 0 < p * Real.log (p / q) + q - p := by linarith
  exact ⟨hpos.le, iff_of_false hpos.ne' heq⟩

/-- Relative entropy for references positive throughout the menu. A zero
probability in the first argument contributes zero. -/
def relative (w : Finset S) (p q : S → ℝ) : ℝ :=
  ∑ s ∈ w, p s * Real.log (p s / q s)

omit [DecidableEq S] in
theorem relative_gap (hp : Row w p) (hq : Row w q) :
    relative w p q = ∑ s ∈ w, (p s * Real.log (p s / q s) + q s - p s) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2.2, hq.2.2, add_sub_cancel_right]
  rfl

/-- Gibbs inequality and its equality criterion on the entire menu simplex. -/
theorem gibbs (hp : Row w p) (hq : Row w q) (pos : ∀ s ∈ w, 0 < q s) :
    0 ≤ relative w p q ∧ (relative w p q = 0 ↔ p = q) := by
  let d (s : S) := p s * Real.log (p s / q s) + q s - p s
  have hd : ∀ s ∈ w, 0 ≤ d s := fun s hs => (scalar _ _ (hp.1 s) (pos s hs)).1
  rw [relative_gap hp hq]
  refine ⟨Finset.sum_nonneg hd, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hd]
  constructor
  · intro h
    funext s
    by_cases hs : s ∈ w
    · exact (scalar _ _ (hp.1 s) (pos s hs)).2.mp (h s hs)
    · rw [hp.2.1 s hs, hq.2.1 s hs]
  · intro h s hs
    exact (scalar _ _ (hp.1 s) (pos s hs)).2.mpr (congrFun h s)

end CQL.LogitEntropy
