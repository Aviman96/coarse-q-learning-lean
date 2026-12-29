module

public import CQL.Avoidance.LinearMoment

/-!
# Uniform local second moments of the observed innovations

Project the common calendar energy estimate on every pre-menu event.
The coefficient uses the operator norm of the actual observation.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Probability Metric
open scoped Topology RealInnerProductSpace
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem projected_energy {I : Type*} [Fintype I] (L : Obs (Pair I)) (w : Pair I) :
    ‖L w‖^2 ≤ ‖L‖^2 * pairedEnergy w := by
  have he : 0 ≤ pairedEnergy w :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn := norm_le_of_pairedEnergy_le (Real.sqrt_nonneg (pairedEnergy w)) (Real.sq_sqrt he).ge
  have hu := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg L))
  simpa only [mul_pow,Real.sq_sqrt he] using pow_le_pow_left₀ (norm_nonneg _) hu 2

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include hm in
omit [Fintype S] [MeasurableSpace A] [MeasurableSpace S] in
theorem positive_budget (a : A) : 0 < 1+M₂ := by
  have hM : 0 ≤ M₂ := (integral_nonneg (μ := R.law a) fun r : ℝ => sq_nonneg r).trans
    (hm.secondMoment _)
  exact add_pos_of_pos_of_nonneg one_pos hM

include h hm
theorem projected_moment (L : Obs (Pair D.ActiveClass)) (n : ℕ) (E : Set Ω)
    (hE : MeasurableSet[h.filtration n] E) :
    (∫ x in E, ‖L (noise D X β κ v₀ n x)‖^2 ∂P) ≤
      (‖L‖^2 * (1+M₂)) * P.real E := by
  obtain ⟨hi,hb⟩ := h.calendarEnergy_bound hm n
  have hx := (observed_innovations h hm L).moment n
  have he : (∫ x in E, calendarEnergy D X β κ v₀ n x ∂P) ≤ (1+M₂)*P.real E := by
    rw [← setIntegral_condExp (h.filtration.le _) hi hE]
    simpa [mul_comm] using integral_mono_ae integrable_condExp.integrableOn
      (integrable_const (1+M₂)) (ae_restrict_of_ae hb (s := E))
  have hu : Integrable (fun x => ‖L (noise D X β κ v₀ n x)‖^2) P := by
    exact (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  refine (integral_mono hu.integrableOn (hi.const_mul (‖L‖^2)).integrableOn
    (fun x => projected_energy L (noise D X β κ v₀ n x))).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end CQL.Avoidance
