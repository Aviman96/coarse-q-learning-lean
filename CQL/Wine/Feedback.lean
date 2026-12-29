module

public import CQL.Wine.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How the conditional composition changes

December 24, lines 716–721 and 739–741. Compare two current logit
policies. Increasing the binary share of a label increases the fraction
of its observations obtained on the competitive menu. The direction of
the change in its assessment depends on the singleton payoff.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Set

def fraction (q : ℝ) := q / (1 + q)

theorem fraction_mono : StrictMonoOn fraction (Icc 0 1) := by
  intro x hx y hy hxy
  unfold fraction
  rw [div_lt_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])]
  linarith

theorem conditional_fractions (z : ℝ) (β : Sensitivity) (v : Valuation Label) :
    conditionalWeight (tree z) β v 0 pair = fraction (share β v) ∧
    conditionalWeight (tree z) β v 1 pair = fraction (1 - share β v) := by
  have hp := (profile_masses z (logitProfile support β v)).1
  let q := share β v
  have h₀ : (logitProfile support β v).val pair 0 = q := (share_eq_logit _ _).symm
  have h₁ : (logitProfile support β v).val pair 1 = 1-q :=
    (profile_rows (logitProfile support β v)).1.trans (congrArg (1 - ·) h₀)
  constructor
  · change (1/3) * (logitProfile support β v).val pair 0 /
      selectionMass (tree z) (logitProfile support β v) 0 = fraction q
    rw [hp, h₀]
    dsimp [fraction]
    rw [one_div, inv_mul_eq_div, div_div_div_cancel_right₀ (by norm_num : (3:ℝ) ≠ 0)]
  · change (1/3) * (logitProfile support β v).val pair 1 /
      selectionMass (tree z) (logitProfile support β v) 1 = fraction (1-q)
    rw [hp, h₁, h₀]
    dsimp [fraction]
    rw [one_div, inv_mul_eq_div, div_div_div_cancel_right₀ (by norm_num : (3:ℝ) ≠ 0)]
    rw [show 1 + (1 - q) = 2 - q by ring]

theorem means_fraction (z : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    means z q 0 = z + (2-z) * fraction q ∧
    means z q 1 = z + (1-z) * fraction (1-q) := by
  have hp : 0 < 1+q := by linarith [hq.1]
  have hc : 0 < 2-q := by linarith [hq.2]
  dsimp [means, fraction]
  rw [show 1 + (1 - q) = 2 - q by ring]
  constructor <;> field_simp <;> ring

theorem feedback {β γ : Sensitivity} {v w : Valuation Label}
    (h : share β v < share γ w) :
    (∀ z, conditionalWeight (tree z) β v 0 pair < conditionalWeight (tree z) γ w 0 pair ∧
      conditionalWeight (tree z) γ w 1 pair < conditionalWeight (tree z) β v 1 pair) ∧
    assessment (tree 0) β v 0 < assessment (tree 0) γ w 0 ∧
    assessment (tree 0) γ w 1 < assessment (tree 0) β v 1 ∧
    assessment (tree (11/3)) γ w 0 < assessment (tree (11/3)) β v 0 ∧
    assessment (tree (11/3)) β v 1 < assessment (tree (11/3)) γ w 1 := by
  have hv := Ioo_subset_Icc_self (share_mem β v)
  have hw := Ioo_subset_Icc_self (share_mem γ w)
  have hb := fraction_mono hv hw h
  have hc : fraction (1-share γ w) < fraction (1-share β v) := by
    apply fraction_mono
    · exact ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
    · exact ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
    · linarith
  constructor
  · intro z
    rw [(conditional_fractions z β v).1, (conditional_fractions z γ w).1,
      (conditional_fractions z β v).2, (conditional_fractions z γ w).2]
    exact ⟨hb,hc⟩
  simp only [assessment_eq, (means_fraction _ hv).1, (means_fraction _ hv).2,
    (means_fraction _ hw).1, (means_fraction _ hw).2]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end CQL.Wine
