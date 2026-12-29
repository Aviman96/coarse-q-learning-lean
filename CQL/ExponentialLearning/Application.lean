module

public import CQL.ExponentialLearning.History
public import CQL.ExponentialLearning.Binomial
public import CQL.ExponentialLearning.Poisson

/-!
# Posterior-mean correspondence for regular scalar exponential families

Main.nef, December 24 manuscript, §5.1, footnote 41, TeX line 1772,
physical PDF page 40. Propriety of the prior and the actual joint posterior
suffices. The path is arbitrary and no subjective sampling assumption is
imposed on the objective model.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace CQL.ExponentialLearning

/-- The probability density in the original natural parameter, with positive
Lebesgue normalizer. No change of carrier or recentering is necessary. -/
theorem Family.dy_density {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω)
    {w z : ℝ} (hp : F.Proper w z) :
    let Z := ∫ θ in F.domain, exp (w * (θ * z - F.A θ))
    0 < Z ∧ F.dy w z = (volume.restrict F.domain).withDensity
      (fun θ ↦ ENNReal.ofReal (exp (w * (θ * z - F.A θ)) / Z)) := by
  let : NeZero F.base := ⟨F.base_ne_zero⟩
  have he (θ : ℝ) : w * (θ * z - F.A θ) = F.logWeight w z θ := by
    rw [logWeight, potential, neg_mul, ← mul_neg, neg_sub]
  dsimp only
  simp_rw [he]
  exact ⟨integral_exp_pos (μ := F.base) (f := F.logWeight w z) hp, rfl⟩

variable {S Ω : Type*} [MeasurableSpace Ω] [Fintype S]
  (F : S → Family Ω) (κ : Prior S) (v : Valuation S) (choice : ℕ → S) (x : ℕ → Ω)

/-- Pointwise version of the joint posterior with its actual normalizer. -/
theorem joint_density (k : ℕ) {d : ℝ} (hd : 0 < d) :
    let prior := Measure.pi (fun s ↦ (F s).dy (κ.val s) (v s))
    jointPosterior F κ v choice x k d = prior.withDensity (fun θ ↦
      ENNReal.ofReal (historyLikelihood F choice x k d θ /
        ∫ u, historyLikelihood F choice x k d u ∂prior)) := by
  have h (θ : S → ℝ) : 0 < historyLikelihood F choice x k d θ :=
    mul_pos hd (Finset.prod_pos fun _ _ ↦ exp_pos _)
  simp only [jointPosterior, ite_eq_left hd, Measure.tilted, exp_log (h _)]

variable [DecidableEq S] {d : ℕ → ℝ}

/-- The coordinate normalizers follow from propriety of the joint posterior.
This equivalence does not assume that the sampling means are integrable. -/
theorem properPath_iff (hd : ∀ k, 0 < d k)
    (hp : ∀ s, (F s).Proper (κ.val s) (v s)) :
    properPath F κ v choice x ↔
      ∀ k, IsProbabilityMeasure (jointPosterior F κ v choice x k (d k)) := by
  refine ⟨fun h k ↦ (path_mean F κ v choice x hd h k (choice k)).1, fun h ↦ ⟨hp, ?_⟩⟩
  intro k s
  rw [(F s).proper_iff (κ.property s) (hp s) _ _ one_pos, center_eq_valuation]
  by_contra hn
  have hzero : (F s).dy (κ.val s + visitsBefore choice k s)
      (learningValuation κ v choice (target F choice x) k s) = 0 :=
    tilted_of_not_integrable (f := (F s).logWeight _ _) hn
  have hu := (h k).measure_univ
  rw [joint_posterior F κ v choice x hp k (hd k)] at hu
  let μ (i : S) := (F i).dy (κ.val i + visitsBefore choice k i)
    (learningValuation κ v choice (target F choice x) k i)
  have hfin : ∀ i, IsFiniteMeasure (μ i) := by
    intro i
    unfold μ Family.dy
    infer_instance
  change Measure.pi μ univ = 1 at hu
  rw [Measure.pi_univ, Finset.prod_eq_zero (Finset.mem_univ s)
    (show μ s univ = 0 by change μ s = 0 at hzero; rw [hzero]; rfl)] at hu
  exact zero_ne_one hu

/-- Main.nef. A class-specific statistic is allowed. At each date this theorem
gives the absolute integrability, weighted average and selected gain update.
The special case with identity statistic is `identity_statistic`. -/
theorem correspondence (hd : ∀ k, 0 < d k)
    (hp : ∀ s, (F s).Proper (κ.val s) (v s))
    (hpost : ∀ k, IsProbabilityMeasure (jointPosterior F κ v choice x k (d k))) :
    (∀ k s, Integrable (fun θ ↦ (F s).mean (θ s)) (jointPosterior F κ v choice x k (d k)) ∧
      pathMean F κ v choice x d k s =
        (κ.val s * v s + ∑ j ∈ dates choice k s, (F s).stat (x j)) /
          (κ.val s + visitsBefore choice k s)) ∧
    pathMean F κ v choice x d 0 = v ∧
    ∀ k s, pathMean F κ v choice x d (k + 1) s = pathMean F κ v choice x d k s +
      visitIndicator choice k s * gain κ choice k s *
        ((F (choice k)).stat (x k) - pathMean F κ v choice x d k s) := by
  have h := (properPath_iff F κ v choice x hd hp).mpr hpost
  refine ⟨?_, path_update F κ v choice x hd h⟩
  intro k s
  have hm := (path_mean F κ v choice x hd h k s).2
  exact ⟨hm.1, hm.2.trans (center_eq_valuation F κ v choice x k s).symm⟩

end CQL.ExponentialLearning
