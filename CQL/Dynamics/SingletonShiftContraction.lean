module

public import CQL.Dynamics.SingletonShiftEstimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! December D.12. One radius at scale t, one gain threshold in βt
and local exponential stability in the original coordinates. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Metric Filter Set
open scoped Topology NNReal
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

private theorem exp_cutoff {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (C : ℝ) :
    ∃ B > (0:ℝ), ∀ θ ≥ B, C * Real.exp (-(θ*η)) < r/4 ∧
      C * θ * Real.exp (-(θ*η)) < 1/2 := by
  have lg : Tendsto (fun θ : ℝ => θ * η) atTop atTop := tendsto_id.atTop_mul_const hη
  have ev : Tendsto (fun θ : ℝ => C * Real.exp (-(θ*η))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp lg).const_mul C
  have ed : Tendsto (fun θ : ℝ => C * θ * Real.exp (-(θ*η))) atTop (𝓝 0) := by
    have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp lg).const_mul (C/η)
    simp only [Function.comp_def,pow_one,mul_zero] at he
    apply he.congr
    intro θ
    field_simp [hη.ne']
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    ((ev.eventually_lt_const (by positivity : 0 < r/4)).and
      (ed.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))))
  exact ⟨B,(hB B le_rfl).1,fun θ hθ => (hB θ hθ).2⟩

omit [DecidableEq S] in
private theorem ball_fixed (f : Valuation S → Valuation S) (u : Valuation S)
    {r : ℝ} (hr : 0 < r) (hmap : MapsTo f (closedBall u r) (ball u (r/2)))
    (hlip : LipschitzOnWith (1/2 : ℝ≥0) f (closedBall u r)) :
    ∃ z ∈ ball u (r/2), z = f z ∧ ∀ y ∈ closedBall u r, y = f y → y = z := by
  let D := closedBall u r
  have self : MapsTo f D D := hmap.mono_right (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  let F := self.restrict f D D
  have hL : LipschitzWith (1/2 : ℝ≥0) F := fun x y => hlip x.property y.property
  have hF : ContractingWith (1/2 : ℝ≥0) F := ⟨by norm_num,hL⟩
  let : Nonempty D := ⟨⟨u,mem_closedBall_self hr.le⟩⟩
  let : CompleteSpace D := isClosed_closedBall.isComplete.completeSpace_coe
  let z := hF.fixedPoint F
  have hfixed : f z.val = z.val := congrArg Subtype.val hF.fixedPoint_isFixedPt
  exact ⟨z.val,hfixed ▸ hmap z.property,hfixed.symm,fun y hy hfy =>
    congrArg Subtype.val (hF.fixedPoint_unique (x := ⟨y,hy⟩) (Subtype.ext hfy.symm))⟩

theorem uniform_for_selector (h : Assumptions T) {H : Finset S} {a : Selector T.support}
    (ha : HitSelector T h H a) :
    ∃ L B r C η : ℝ, 0 < L ∧ 0 < B ∧ 0 < r ∧ 0 < C ∧ 0 < η ∧
    ∀ t ≥ L, ∀ β : Sensitivity, B ≤ (β:ℝ)*t →
    ∃ v ∈ ball (t • shareCenter T a) (t*r/2), StableWinners (shift T (-t)) a β v ∧
      (∀ w ∈ closedBall (t • shareCenter T a) (t*r), IsSVE (shift T (-t)) β w → w = v) ∧
      ‖v - selectorValues T a (-t)‖ ≤ C*t*Real.exp (-(((β:ℝ)*t)*η)) := by
  obtain ⟨r,η,C,hr,hη,hC,est⟩ := low_estimates T h ha
  obtain ⟨B,hB,cut⟩ := exp_cutoff hη hr C
  let L := max 1 (4 * magnitude T / r)
  have hl : 1 ≤ L := le_max_left _ _
  refine ⟨L,B,r,C,η,zero_lt_one.trans_le hl,hB,hr,hC,hη,?_⟩
  intro t ht β hβ
  let u := t • shareCenter T a
  let U := shift T (-t)
  have ht' : 0 < t := zero_lt_one.trans_le (hl.trans ht)
  have hp : 0 < β := by
    by_contra! hn
    have nonpos : (β:ℝ)*t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) ht'.le
    exact hB.not_ge (hβ.trans nonpos)
  have center : magnitude T ≤ t*r/4 := by
    have hb : 4 * magnitude T / r ≤ t := (le_max_right _ _).trans ht
    linarith only [(div_le_iff₀ hr).mp hb]
  obtain ⟨valSmall,derSmall⟩ := cut _ hβ
  have maps : MapsTo (assessment U β) (closedBall u (t*r)) (ball u (t*r/2)) := by
    intro v hv
    have err := (est t (hl.trans ht) β v hv).2.1
    have near := (shareCenter_error T h a t).trans center
    have sum := dist_triangle (assessment U β v) (selectorValues T a (-t)) u
    simp only [dist_eq_norm] at sum
    rw [mem_ball,dist_eq_norm]
    change ‖assessment U β v - selectorValues T a (-t)‖ ≤ _ at err
    change ‖selectorValues T a (-t) - u‖ ≤ _ at near
    linarith only [sum,err,near,mul_lt_mul_of_pos_left valSmall ht']
  have lip : LipschitzOnWith (1/2 : ℝ≥0) (assessment U β) (closedBall u (t*r)) :=
    (convex_closedBall u (t*r)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun v _ => (hasFDerivAt_assessment U β v).differentiableAt) (fun v hv => by
        change ‖fderiv ℝ (assessment U β) v‖ ≤ (1/2 : ℝ)
        exact opNorm_le_of_rowSums _ (by norm_num) fun i => ((est t (hl.trans ht) β v hv).2.2 i).trans derSmall.le)
  have radius := mul_pos ht' hr
  obtain ⟨v,hv,fix,unique⟩ := ball_fixed (assessment U β) u radius maps lip
  have closed : v ∈ closedBall u (t*r) := mem_closedBall.mpr ((mem_ball.mp hv).le.trans (by linarith))
  obtain ⟨sel,err,_⟩ := est t (hl.trans ht) β v closed
  have sve : IsSVE U β v := fix
  have stable := sve.localExponential_on_both_of_contraction radius hv (by norm_num) lip
  refine ⟨v,hv,⟨⟨sve,stable⟩,sel,winner_probability hp sel⟩,unique,?_⟩
  change ‖assessment U β v - selectorValues T a (-t)‖ ≤ _ at err
  rwa [← fix] at err

end CQL.HighSingleton
