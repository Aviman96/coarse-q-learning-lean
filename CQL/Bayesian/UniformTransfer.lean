module

public import CQL.Bayesian.LawBalls
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Sending concentration neighborhoods to model laws

For any sequence of priors meeting the finite concentration condition
with tolerances tending to zero, the induced priors converge weakly to
the point mass on the target vector of laws.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
variable {S Y B : Type*} [Fintype S] [Fintype Y]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : (S → Y → ℝ) → B} {q : S → Law Y}

theorem near_inherits (hf : LipschitzWith 1 f) {P : Measure (S → Y → ℝ)}
    [IsProbabilityMeasure P] {δ : ℝ} (hd : 0 < δ) (hp : concentrated P q δ) :
    1-δ < (P.map f).real (ball (f (weights q)) δ) := by
  refine lt_of_lt_of_le hp ?_
  rw [near_ball _ hd,measureReal_def,measureReal_def,Measure.map_apply
    hf.continuous.measurable measurableSet_ball]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  exact (hf.dist_le_mul x (weights q)).trans_lt (by simpa using (mem_ball.mp hx))

theorem weak_limit (hf : LipschitzWith 1 f)
    {P : ℕ → ProbabilityMeasure (S → Y → ℝ)} {δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < δ n ∧
      concentrated (P n : Measure (S → Y → ℝ)) q (δ n)) :
    Tendsto (fun n => (P n).map f) atTop (𝓝 (diracProba (f (weights q)))) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  by_cases hu : f (weights q) ∈ G
  · rw [diracProba_toMeasure_apply_of_mem hu]
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hu)
    have ht : Tendsto (fun n => ENNReal.ofReal (1-δ n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1-0)).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hd)
    refine ht.liminf_eq.ge.trans (liminf_le_liminf ?_)
    filter_upwards [hp,hd.eventually (gt_mem_nhds hr)] with n hn hnr
    have hh := near_inherits hf hn.1 hn.2
    exact (ENNReal.ofReal_le_of_le_toReal hh.le).trans (measure_mono
      ((ball_subset_ball hnr.le).trans hr'))
  · simp [diracProba_toMeasure_apply,hu]

end CQL.Bayesian.Thickness
