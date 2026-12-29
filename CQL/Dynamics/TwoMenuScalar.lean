module

public import CQL.Dynamics.TwoMenuForm
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! December 24, Appendix C.6, lines 3993–4018, physical p. 77.
Two positive menu masses and two nonnegative outside exponential sums
determine a common conditional probability on all shared classes. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL

/-- Menu masses `p, q` and respective outside sums `c, d`. -/
structure TwoMenuWeights where
  p : ℝ
  q : ℝ
  c : ℝ
  d : ℝ
  hp : 0 < p
  hq : 0 < q
  hc : 0 ≤ c
  hd : 0 ≤ d

namespace TwoMenuWeights
variable (W : TwoMenuWeights)

def H (x : ℝ) : ℝ := W.p / (x + W.c) + W.q / (x + W.d)

def Q (x : ℝ) : ℝ := W.p * (x + W.d) / (W.p * (x + W.d) + W.q * (x + W.c))

theorem Hpos (x : ℝ) (hx : 0 < x) : 0 < W.H x :=
  add_pos (div_pos W.hp (add_pos_of_pos_of_nonneg hx W.hc))
    (div_pos W.hq (add_pos_of_pos_of_nonneg hx W.hd))

theorem Hcont : ContinuousOn W.H (Ioi 0) := by
  unfold H
  refine ContinuousOn.add (ContinuousOn.div ?_ ?_ ?_) (ContinuousOn.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · exact fun _ hx => (add_pos_of_pos_of_nonneg hx W.hc).ne'
  · fun_prop
  · fun_prop
  · exact fun _ hx => (add_pos_of_pos_of_nonneg hx W.hd).ne'

private theorem denominator_pos {x : ℝ} (hx : 0 < x) :
    0 < W.p * (x + W.d) + W.q * (x + W.c) :=
  add_pos (mul_pos W.hp (add_pos_of_pos_of_nonneg hx W.hd))
    (mul_pos W.hq (add_pos_of_pos_of_nonneg hx W.hc))

theorem Q_eq {x : ℝ} (hx : 0 < x) : W.Q x = (W.p / (x + W.c)) / W.H x := by
  have hc := add_pos_of_pos_of_nonneg hx W.hc
  have hd := add_pos_of_pos_of_nonneg hx W.hd
  have hp := W.denominator_pos hx
  rw [eq_div_iff (W.Hpos _ hx).ne']
  unfold Q H
  field_simp

theorem Q_mem_Ioo {x : ℝ} (hx : 0 < x) : W.Q x ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (mul_pos W.hp (add_pos_of_pos_of_nonneg hx W.hd)) (W.denominator_pos hx),
    (div_lt_one (W.denominator_pos hx)).mpr
      (lt_add_of_pos_right _ (mul_pos W.hq (add_pos_of_pos_of_nonneg hx W.hc)))⟩

theorem Qsmooth : ContDiffOn ℝ 1 W.Q (Ioi 0) := by
  unfold Q
  apply ContDiffOn.div
  · fun_prop
  · fun_prop
  · exact fun _ hx => (W.denominator_pos hx).ne'

theorem Qmono (hlt : W.d < W.c) : StrictMonoOn W.Q (Ioi 0) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff₀ (W.denominator_pos hx) (W.denominator_pos hy)).mpr
  apply sub_pos.mp
  convert mul_pos (mul_pos W.hp W.hq) (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hlt)) using 1
  ring

theorem Q_constant (he : W.d = W.c) {x : ℝ} (hx : 0 < x) : W.Q x = W.p / (W.p + W.q) := by
  unfold Q
  rw [he, ← add_mul, mul_div_mul_right _ _ (add_pos_of_pos_of_nonneg hx W.hc).ne']

/-- For arbitrary affine coefficients the scalar fixed points lie in the open
unit interval. Analytic isolation gives finiteness even for multiple roots. -/
theorem finite_fixedPoints {S : Type*} (I : Finset S) (hne : I.Nonempty)
    (a b : Valuation S) (β : Sensitivity) :
    Set.Finite {y : ℝ | W.Q (∑ j ∈ I, Real.exp ((β:ℝ)*(a j + b j*y))) = y} := by
  let s := fun y : ℝ => ∑ j ∈ I, Real.exp ((β:ℝ)*(a j + b j*y))
  let f := fun y : ℝ => W.Q (s y) - y
  have hs (y : ℝ) : 0 < s y := Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  have hf : AnalyticOnNhd ℝ f univ := by
    intro y _
    have ha : AnalyticAt ℝ s y := by
      apply Finset.analyticAt_fun_sum
      intro i _
      exact (analyticAt_const.fun_mul
        (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))).rexp
    exact ((analyticAt_const.fun_mul (ha.fun_add analyticAt_const)).fun_div
      ((analyticAt_const.fun_mul (ha.fun_add analyticAt_const)).fun_add
        (analyticAt_const.fun_mul (ha.fun_add analyticAt_const)))
      (W.denominator_pos (hs y)).ne').fun_sub analyticAt_id
  have hne' : f ≠ 0 := by
    intro hz
    exact (sub_pos.mpr (W.Q_mem_Ioo (hs 0)).1).ne' (congrFun hz 0)
  have hc : Continuous f := continuousOn_univ.mp hf.continuousOn
  have hb : {y | f y = 0} ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    have he : W.Q (s y) = y := sub_eq_zero.mp hy
    exact he ▸ Ioo_subset_Icc_self (W.Q_mem_Ioo (hs y))
  change Set.Finite {y | W.Q (s y) = y}
  rw [show {y | W.Q (s y) = y} = {y | f y = 0} by ext y; exact sub_eq_zero.symm]
  apply (isCompact_Icc.of_isClosed_subset (isClosed_eq hc continuous_const) hb).finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro x _
  rw [inf_principal_eq_bot]
  exact ((hf x trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    (fun h => hne' (hf.eq_of_eventuallyEq analyticOnNhd_const h))

end TwoMenuWeights
end CQL
