module

public import CQL.ExponentialLearning.Integral
import Mathlib.Tactic.Ring

/-!
# Pointwise likelihood conditioning

December 24, §5.1, footnote 41. The finite set can select only the dates at
which a given class was sampled. The factor `d` includes any parameter-independent
part of the history likelihood. The conditioning statements require it to be
strictly positive. No event of positive singleton probability is required.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter

namespace CQL.ExponentialLearning.Family

variable {Ω ι : Type*} [MeasurableSpace Ω] (F : Family Ω)

/-- Joint likelihood in one parameter for a fixed compatible history. -/
def evidence (s : Finset ι) (x : ι → Ω) (d θ : ℝ) : ℝ :=
  d * ∏ j ∈ s, F.likelihood (x j) θ

theorem evidence_pos (s : Finset ι) (x : ι → Ω) {d : ℝ} (hd : 0 < d) (θ : ℝ) :
    0 < F.evidence s x d θ :=
  mul_pos hd (Finset.prod_pos fun _ _ ↦ exp_pos _)

/-- Bayes updating with the observed likelihood relative to the prior. -/
def posterior (w z : ℝ) (s : Finset ι) (x : ι → Ω) (d : ℝ) : Measure ℝ :=
  if 0 < d then (F.dy w z).tilted (fun θ ↦ log (F.evidence s x d θ)) else 0

/-- Zero likelihood does not yield a probability posterior. -/
theorem posterior_zero (w z : ℝ) (s : Finset ι) (x : ι → Ω) :
    F.posterior w z s x 0 = 0 := by simp [posterior]

/-- The actual density is likelihood divided by its prior integral. -/
theorem posterior_density (w z : ℝ) (s : Finset ι) (x : ι → Ω) {d : ℝ} (hd : 0 < d) :
    F.posterior w z s x d = (F.dy w z).withDensity
      (fun θ ↦ ENNReal.ofReal (F.evidence s x d θ /
        ∫ u, F.evidence s x d u ∂F.dy w z)) := by
  simp only [posterior, ite_eq_left hd, Measure.tilted, exp_log (F.evidence_pos s x hd _)]

/-- Updated center after a finite sample. -/
def center (w z : ℝ) (s : Finset ι) (x : ι → Ω) : ℝ :=
  (w * z + ∑ j ∈ s, F.stat (x j)) / (w + s.card)

theorem log_update {w : ℝ} (hw : 0 < w) (z : ℝ) (s : Finset ι) (x : ι → Ω)
    {d : ℝ} (hd : 0 < d) (θ : ℝ) :
    F.logWeight w z θ + log (F.evidence s x d θ) =
      log d + F.logWeight (w + s.card) (F.center w z s x) θ := by
  have hn := add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg (α := ℝ) s.card)
  have hc : (w + s.card) * F.center w z s x = w * z + ∑ j ∈ s, F.stat (x j) :=
    mul_div_cancel₀ _ hn.ne'
  have hl (j : ι) : 0 < F.likelihood (x j) θ := exp_pos _
  rw [evidence, log_mul hd.ne' (Finset.prod_pos (fun j _ ↦ hl j)).ne',
    log_prod (fun j _ ↦ (hl j).ne')]
  simp only [likelihood, log_exp, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, logWeight, potential]
  linear_combination -θ * hc

theorem tilted_shift (μ : Measure Ω) (g : Ω → ℝ) (b : ℝ) :
    μ.tilted (fun t ↦ b + g t) = μ.tilted g := by
  simp only [Measure.tilted, exp_add, integral_const_mul, mul_div_mul_left _ _ (exp_pos b).ne']

/-- The posterior is exactly another conjugate law. All positive factors
independent of the natural parameter cancel. -/
theorem conjugacy {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z)
    (s : Finset ι) (x : ι → Ω) {d : ℝ} (hd : 0 < d) :
    F.posterior w z s x d = F.dy (w + s.card) (F.center w z s x) := by
  rw [posterior, ite_eq_left hd, dy, tilted_tilted (f := F.logWeight w z) hp]
  exact (congrArg F.base.tilted (funext (F.log_update hw z s x hd))).trans
    (tilted_shift _ _ _)

/-- Under a proper prior and positive history factor, integrability of the
actual likelihood is equivalent to propriety of the updated parameters. -/
theorem proper_iff {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z)
    (s : Finset ι) (x : ι → Ω) {d : ℝ} (hd : 0 < d) :
    Integrable (F.evidence s x d) (F.dy w z) ↔
      F.Proper (w + s.card) (F.center w z s x) := by
  have h (θ : ℝ) : exp (F.logWeight w z θ) * F.evidence s x d θ =
      d * F.weight (w + s.card) (F.center w z s x) θ := by
    have e := congrArg exp (F.log_update hw z s x hd θ)
    rwa [exp_add, exp_add, exp_log hd, exp_log (F.evidence_pos s x hd θ)] at e
  rw [dy, integrable_tilted_iff (f := F.logWeight w z) hp]
  simp_rw [smul_eq_mul, h]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hd.ne') _

/-- The finite-history theorem. It covers the empty sample and every positive
real prior count. The posterior expectation averages the sampling mean. -/
theorem posterior_mean {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z)
    {s : Finset ι} {x : ι → Ω} {d : ℝ} (hd : 0 < d)
    (hi : Integrable (F.evidence s x d) (F.dy w z)) :
    0 < (∫ t, F.evidence s x d t ∂F.dy w z) ∧
    IsProbabilityMeasure (F.posterior w z s x d) ∧
    Integrable F.mean (F.posterior w z s x d) ∧
    (∫ θ, F.mean θ ∂F.posterior w z s x d) =
      (w * z + ∑ j ∈ s, F.stat (x j)) / (w + s.card) ∧
    (∫ θ, (∫ r, F.stat r ∂F.law θ) ∂F.posterior w z s x d) =
      (w * z + ∑ j ∈ s, F.stat (x j)) / (w + s.card) := by
  have hprob := F.dy_probability hp
  have hn : 0 < ∫ t, F.evidence s x d t ∂F.dy w z := by
    have he : (fun t ↦ exp (log (F.evidence s x d t))) = F.evidence s x d :=
      funext fun _ ↦ exp_log (F.evidence_pos s x hd _)
    rw [← he] at hi ⊢
    exact integral_exp_pos hi
  have hu := (F.proper_iff hw hp s x hd).mp hi
  have hw' := add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg (α := ℝ) s.card)
  obtain ⟨hint, hmean⟩ := F.dy_mean hw' hu
  rw [F.conjugacy hw hp s x hd]
  refine ⟨hn, F.dy_probability hu, hint, hmean, ?_⟩
  refine Eq.trans (integral_congr_ae ?_) hmean
  apply Filter.Eventually.filter_mono (tilted_absolutelyContinuous F.base _).ae_le
  exact ae_restrict_of_forall_mem F.regular.measurableSet fun _ ht ↦ (F.sampling ht).2.2

end CQL.ExponentialLearning.Family
