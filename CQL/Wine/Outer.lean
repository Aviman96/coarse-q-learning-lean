module

public import CQL.Wine.Spectrum
public import CQL.Wine.Interior
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low singleton payoffs, the two outside intervals

On [0,1/4] and [1/2,1] the valuation gap is bounded away from zero.
Consequently the logit slope is uniformly exponentially small, including
the factor of sensitivity. This gives existence, exclusion of further
roots and the stability estimates on one common tail.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

def bound (β : Sensitivity) := Real.exp (-((β:ℝ) * (1/40)))

def Large (β : Sensitivity) : Prop :=
  32 < (β:ℝ) ∧ bound β < 1/4 ∧ β * bound β < 1/4

theorem bound_limits :
    Tendsto bound atTop (𝓝 0) ∧ Tendsto (fun β : Sensitivity => β * bound β) atTop (𝓝 0) := by
  have ht := (NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).atTop_mul_const
    (by norm_num : (0:ℝ) < 1/40)
  refine ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp ht, ?_⟩
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul 40
  rw [mul_zero] at h
  refine h.congr fun β => ?_
  dsimp [bound]
  ring

theorem eventually_large : ∀ᶠ β in atTop, Large β :=
  ((NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).eventually
    (eventually_gt_atTop 32)).and
    ((bound_limits.1.eventually (gt_mem_nhds (by norm_num))).and
      (bound_limits.2.eventually (gt_mem_nhds (by norm_num))))

variable {β : Sensitivity} {q : ℝ}

private theorem sigmoid_small (β : Sensitivity) {x : ℝ} (hx : x ≤ -(1/40)) :
    Real.sigmoid (β * x) ≤ bound β := by
  have h := Real.sigmoid_le (mul_le_mul_of_nonneg_left hx β.coe_nonneg)
  rw [mul_neg, ← Real.sigmoid_mul_rexp_neg] at h
  exact h.trans (mul_le_of_le_one_left (Real.exp_pos _).le (Real.sigmoid_le_one _))

theorem left_small (β : Sensitivity) (hq : q ∈ Icc (0 : ℝ) (1/4)) :
    Real.sigmoid (β * gap 0 q) ≤ bound β := by
  apply sigmoid_small
  have h := low_strictMono.monotoneOn
    (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1, by linarith [hq.2]⟩)
    (show (1/4:ℝ) ∈ Icc 0 1 by norm_num) hq.2
  exact h.trans (by norm_num [gap, means])

theorem right_small (β : Sensitivity) (hq : q ∈ Icc (1/2 : ℝ) 1) :
    1 - Real.sigmoid (β * gap 0 q) ≤ bound β := by
  rw [← Real.sigmoid_neg, ← mul_neg]
  apply sigmoid_small
  have h := low_strictMono.monotoneOn (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
    (show q ∈ Icc (0:ℝ) 1 from ⟨by linarith [hq.1], hq.2⟩) hq.1
  exact neg_le_neg ((by norm_num [gap, means] : (1/40:ℝ) ≤ gap 0 (1/2)).trans h)

theorem low_partition_signs (h : Large β) : residual 0 β (1/4) < 0 ∧ 0 < residual 0 β (1/2) := by
  refine ⟨sub_neg.mpr ((left_small β (q := 1/4) (by norm_num)).trans_lt h.2.1), sub_pos.mpr ?_⟩
  linarith [right_small β (q := 1/2) (by norm_num), h.2.1]

def Outer (q : ℝ) : Prop := q ∈ Icc (0 : ℝ) (1/4) ∨ q ∈ Icc (1/2 : ℝ) 1

theorem Outer.unit (ho : Outer q) : q ∈ Icc (0:ℝ) 1 := by
  rcases ho with h | h
  · exact ⟨h.1, by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], h.2⟩

theorem outer_gain_bound (β : Sensitivity) (ho : Outer q) :
    gain β (Real.sigmoid (β * gap 0 q)) ≤ β * bound β := by
  unfold gain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  rcases ho with h | h
  · exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _)
      (sub_le_self 1 (Real.sigmoid_nonneg _))).trans (left_small β h)
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.sigmoid_le_one _))
      (Real.sigmoid_le_one _)).trans (right_small β h)

theorem outer_contraction (h : Large β) (ho : Outer q) :
    -1 + gain β (Real.sigmoid (β * gap 0 q)) * slope 0 q < 0 := by
  have h₁ := (outer_gain_bound β ho).trans_lt h.2.2
  obtain ⟨h₂, h₃⟩ := low_slope_bounds ho.unit
  linarith [mul_lt_mul_of_pos_right h₁ (show 0 < slope 0 q by linarith)]

theorem outer_negative (h : Large β) (ho : Outer q) (hr : Root 0 β q) :
    eigen 0 β q < 0 := by
  have hn := outer_contraction h ho
  rw [show Real.sigmoid (β * gap 0 q) = q from hr] at hn
  exact hn

theorem outer_strictAnti (h : Large β) {a b : ℝ}
    (ho : ∀ x ∈ Icc a b, Outer x) : StrictAntiOn (residual 0 β) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((residual_continuous 0 β).mono fun x hx => (ho x hx).unit)
  intro x hx
  have hm := ho x (interior_subset hx)
  have hd := ((Real.hasDerivAt_sigmoid _).comp x
    ((gap_derivative 0 hm.unit).const_mul (β : ℝ))).sub (hasDerivAt_id' x)
  rw [show deriv (residual 0 β) x = _ from hd.deriv]
  have hn := outer_contraction h hm
  unfold gain at hn
  linarith only [hn]

theorem outer_gain_limit {q : Sensitivity → ℝ}
    (hr : ∀ᶠ β in atTop, Root 0 β (q β) ∧ Outer (q β)) :
    Tendsto (fun β => gain β (q β)) atTop (𝓝 0) ∧
    Tendsto (fun β => eigen 0 β (q β)) atTop (𝓝 (-1)) := by
  have hp : ∀ᶠ β in atTop, 0 ≤ gain β (q β) := by
    filter_upwards [hr] with β h
    exact mul_nonneg (mul_nonneg β.coe_nonneg h.2.unit.1) (sub_nonneg.mpr h.2.unit.2)
  have hg : Tendsto (fun β => gain β (q β)) atTop (𝓝 0) := by
    refine squeeze_zero' hp ?_ bound_limits.2
    filter_upwards [hr] with β h
    have hu := outer_gain_bound β h.2
    rwa [show Real.sigmoid (β * gap 0 (q β)) = q β from h.1] at hu
  have he : Tendsto (fun β => gain β (q β) * slope 0 (q β)) atTop (𝓝 0) := by
    have ht := hg.mul_const 3
    rw [zero_mul] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [hp, hr] with β hb h
      exact mul_nonneg hb (le_trans (by norm_num) (low_slope_bounds h.2.unit).1)
    · filter_upwards [hp, hr] with β hb h
      exact mul_le_mul_of_nonneg_left (low_slope_bounds h.2.unit).2 hb
  have ht := he.const_add (-1)
  rw [add_zero] at ht
  exact ⟨hg,ht⟩

end CQL.Wine
