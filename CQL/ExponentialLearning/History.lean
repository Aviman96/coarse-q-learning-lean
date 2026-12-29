module

public import CQL.ExponentialLearning.Posterior
public import CQL.Core.HarmonicIdentities
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Updating independent class parameters along the visit clock

December 24, §5.1, physical pp. 39–40. Conditional on a fixed realized
history, the parameter-independent factor may include the likelihood of
the menus and choices. The reward likelihood factors by the observed classes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter

namespace CQL.ExponentialLearning

variable {S Ω : Type*} [MeasurableSpace Ω]

private theorem tilted_product [Fintype S] (μ : S → Measure ℝ)
    [∀ s, IsProbabilityMeasure (μ s)] (g : S → ℝ → ℝ) :
    (Measure.pi μ).tilted (fun θ ↦ ∑ s, g s (θ s)) =
      Measure.pi (fun s ↦ (μ s).tilted (g s)) := by
  symm
  apply Measure.pi_eq
  intro u hu
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hu)]
  simp_rw [Real.exp_sum, integral_div, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun s t ↦ exp (g s t)), ← Finset.prod_div_distrib]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ div_nonneg
    (integral_nonneg (fun _ ↦ (exp_pos _).le)) (integral_nonneg (fun _ ↦ (exp_pos _).le)))]
  exact Finset.prod_congr rfl fun s _ ↦ by
    rw [tilted_apply_eq_ofReal_integral' _ (hu s), integral_div]

variable (F : S → Family Ω) (κ : Prior S) (v : Valuation S) (choice : ℕ → S) (x : ℕ → Ω)

/-- Update target at the chosen class. -/
def target (k : ℕ) : ℝ := (F (choice k)).stat (x k)

variable [DecidableEq S]

/-- Dates of observation of class `s` strictly before `k`. -/
def dates (k : ℕ) (s : S) : Finset ℕ := (Finset.range k).filter (fun j ↦ choice j = s)

theorem center_eq_valuation (k : ℕ) (s : S) :
    (F s).center (κ.val s) (v s) (dates choice k s) x =
      learningValuation κ v choice (target F choice x) k s := by
  rw [learningValuation_eq_sampleAverage, Family.center, dates, Finset.sum_filter]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : choice j = s <;> simp [visitIndicator, h, target]

variable [Fintype S]

/-- Full likelihood of the observed rewards with a positive scalar factor
for the rest of the history. -/
def historyLikelihood (k : ℕ) (d : ℝ) (θ : S → ℝ) : ℝ :=
  d * ∏ j ∈ Finset.range k, (F (choice j)).likelihood (x j) (θ (choice j))

/-- Likelihood posterior from the product prior. -/
def jointPosterior (k : ℕ) (d : ℝ) : Measure (S → ℝ) :=
  if 0 < d then
    (Measure.pi (fun s ↦ (F s).dy (κ.val s) (v s))).tilted
      (fun θ ↦ log (historyLikelihood F choice x k d θ))
  else 0

private theorem log_history (k : ℕ) {d : ℝ} (hd : 0 < d) (θ : S → ℝ) :
    log (historyLikelihood F choice x k d θ) =
      log d + ∑ s, log ((F s).evidence (dates choice k s) x 1 (θ s)) := by
  have he : historyLikelihood F choice x k d θ =
      d * ∏ s, (F s).evidence (dates choice k s) x 1 (θ s) := by
    unfold historyLikelihood
    congr 1
    rw [← Finset.prod_fiberwise (Finset.range k) choice]
    apply Finset.prod_congr rfl
    intro s _
    rw [Family.evidence, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  have h (s : S) := (F s).evidence_pos (dates choice k s) x one_pos (θ s)
  rw [he, log_mul hd.ne' (Finset.prod_pos fun s _ ↦ h s).ne',
    log_prod (fun s _ ↦ (h s).ne')]

/-- Conditioning the full history gives the product of the updated conjugate laws.
The class index is filtered by the actual choices. -/
theorem joint_posterior (hp : ∀ s, (F s).Proper (κ.val s) (v s))
    (k : ℕ) {d : ℝ} (hd : 0 < d) :
    jointPosterior F κ v choice x k d = Measure.pi (fun s ↦
      (F s).dy (κ.val s + visitsBefore choice k s)
        (learningValuation κ v choice (target F choice x) k s)) := by
  have hprior : ∀ s, IsProbabilityMeasure ((F s).dy (κ.val s) (v s)) :=
    fun s ↦ (F s).dy_probability (hp s)
  rw [jointPosterior, ite_eq_left hd, funext (log_history F choice x k hd), Family.tilted_shift,
    tilted_product _ (fun s t ↦ log ((F s).evidence (dates choice k s) x 1 t))]
  congr 1
  funext s
  rw [← center_eq_valuation]
  have he := (F s).conjugacy (κ.property s) (hp s) (dates choice k s) x one_pos
  rw [Family.posterior, ite_eq_left one_pos] at he
  exact he

/-- The expected mean of the sampling law in the selected coordinate of the
joint posterior. -/
def pathMean (d : ℕ → ℝ) (k : ℕ) (s : S) : ℝ :=
  ∫ θ, (F s).mean (θ s) ∂jointPosterior F κ v choice x k (d k)

/-- The finite-history assumptions concern only the prior and the likelihood,
without any moment requirement on the posterior. -/
def properPath : Prop :=
  (∀ s, (F s).Proper (κ.val s) (v s)) ∧
  ∀ k s, Integrable ((F s).evidence (dates choice k s) x 1) ((F s).dy (κ.val s) (v s))

theorem path_mean {d : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hp : properPath F κ v choice x)
    (k : ℕ) (s : S) :
    IsProbabilityMeasure (jointPosterior F κ v choice x k (d k)) ∧
    Integrable (fun θ ↦ (F s).mean (θ s)) (jointPosterior F κ v choice x k (d k)) ∧
    pathMean F κ v choice x d k s = learningValuation κ v choice (target F choice x) k s := by
  let v' := learningValuation κ v choice (target F choice x) k
  let w (i : S) := κ.val i + (visitsBefore choice k i : ℝ)
  let μ (i : S) := (F i).dy (w i) (v' i)
  have hu (i : S) : (F i).Proper (w i) (v' i) := by
    have hh := ((F i).proper_iff (κ.property i) (hp.1 i)
      (dates choice k i) x one_pos).mp (hp.2 k i)
    rw [center_eq_valuation] at hh
    exact hh
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (F i).dy_probability (hu i)
  have hm := (F s).dy_mean (prior_add_visitsBefore_pos κ choice k s) (hu s)
  rw [pathMean, joint_posterior F κ v choice x hp.1 k (hd k)]
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.pi μ)),
    integrable_comp_eval (μ := μ) (i := s) hm.1, ?_⟩
  exact (integral_comp_eval (μ := μ) (i := s) hm.1.aestronglyMeasurable).trans hm.2

/-- All dates, including time zero and dates with a visit to a different label. -/
theorem path_update {d : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hp : properPath F κ v choice x) :
    pathMean F κ v choice x d 0 = v ∧
    ∀ k s, pathMean F κ v choice x d (k + 1) s = pathMean F κ v choice x d k s +
      visitIndicator choice k s * gain κ choice k s *
        (target F choice x k - pathMean F κ v choice x d k s) := by
  have h (k : ℕ) (s : S) := (path_mean F κ v choice x hd hp k s).2.2
  exact ⟨funext (h 0), fun k s ↦ by rw [h, h, learningValuation_succ]⟩

/-- For identity sufficient statistics the valuation is the original CQL process. -/
theorem identity_statistic (G : S → Family ℝ) (r : ℕ → ℝ)
    (hid : ∀ s, (G s).stat = id) {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hp : properPath G κ v choice r) :
    pathMean G κ v choice r d = learningValuation κ v choice r := by
  have he : target G choice r = r := funext fun _ ↦ by simp [target, hid]
  funext k s
  rw [(path_mean G κ v choice r hd hp k s).2.2, he]

end CQL.ExponentialLearning
