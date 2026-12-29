module

public import CQL.Folds.Cramer
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Monotone halves of an analytic fold

Orient the height by multiplying by the signed augmented determinant
at the turning point. In this coordinate both sides rise strictly
away from the center.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Filter Set Metric
open scoped Topology

structure Turning (b : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  center : b 0 = 0
  continuous : ContinuousOn b (Icc (-r) r)
  left : StrictAntiOn b (Icc (-r) 0)
  right : StrictMonoOn b (Icc 0 r)

theorem symmetric_segment {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (-r) r, P t := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨r/2,half_pos hr,?_⟩
  rintro t ⟨ht,ht'⟩
  apply h
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E × ℝ → E} {p : E × ℝ} {g : E × ℝ → E × ℝ} {x : ℝ → E × ℝ}

def height (H : E × ℝ → E) (p : E × ℝ) (x : ℝ → E × ℝ) (t : ℝ) :=
  foldJacobian H p * ((x t).2 - p.2)

theorem IsCramerChart.turning (c : IsCramerChart H p g x) (hH : AnalyticAt ℝ H p)
    {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ r : ℝ, Turning (height H p x) r ∧ ∀ t ∈ Icc (-r) r, P t := by
  let J := foldJacobian H
  have hn : J p ≠ 0 := by
    simpa only [c.at_zero] using c.jacobian_ne.self_of_nhds
  have ha : ContinuousAt (fun t => J (x t)) 0 := by
    have hc : ContinuousAt J (x 0) := by
      rw [c.at_zero]
      exact (analyticAt_foldJacobian hH).continuousAt
    exact hc.comp c.analytic.continuousAt
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), 0 < J p / J (x t) :=
    (continuousAt_const.div ha (by rw [c.at_zero]; exact hn)).eventually
      (lt_mem_nhds (by change 0 < J p / J (x 0); rw [c.at_zero,div_self hn]; exact zero_lt_one))
  obtain ⟨r,hr,hd⟩ := symmetric_segment (hp.and (c.parameter_derivative.and hq))
  have he (t : ℝ) (ht : t ∈ Icc (-r) r) :
      HasDerivAt (height H p x) ((J p / J (x t))*t) t := by
    rw [show (J p/J (x t))*t = J p*(t/J (x t)) by ring]
    exact ((hd t ht).2.1.sub_const p.2).const_mul (J p)
  have hc : ContinuousOn (height H p x) (Icc (-r) r) :=
    fun t ht => (he t ht).continuousAt.continuousWithinAt
  have hl : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc_right hr.le
  have hu : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (neg_nonpos.mpr hr.le)
  refine ⟨r,⟨hr,by simp [height,c.at_zero],hc,?_,?_⟩,fun t ht => (hd t ht).1⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hl)
    intro t ht
    rw [interior_Icc] at ht
    have ht' := hl (Ioo_subset_Icc_self ht)
    rw [(he t ht').deriv]
    exact mul_neg_of_pos_of_neg (hd t ht').2.2 ht.2
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono hu)
    intro t ht
    rw [interior_Icc] at ht
    have ht' := hu (Ioo_subset_Icc_self ht)
    rw [(he t ht').deriv]
    exact mul_pos (hd t ht').2.2 ht.1

end CQL.Folds
