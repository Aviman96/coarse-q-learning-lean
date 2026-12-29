module

public import CQL.Avoidance.PairTest
public import CQL.Avoidance.Expanding

/-!
# The predictable subtraction has zero score

Every history-restricted covariance equals the corresponding first
absolute moment. A lower bound on the conditional absolute real part
is sufficient.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℂ}
    {E : Set Ω} {n : ℕ} {b : ℝ}

theorem Innovations.forecast_score (h : Innovations P F X) (hE : MeasurableSet[F n] E) :
    (∫ ω in E, ⟪forecast P F X n ω,X n ω⟫ ∂P) = 0 := by
  have hi := inner_integrable (forecast_moment P F X n) (h.moment n)
  rw [← setIntegral_condExp (F.le n) hi hE]
  refine Eq.trans (b := ∫ _ in E, (0 : ℝ) ∂P) (integral_congr_ae ?_) (by simp)
  apply ae_restrict_of_ae
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (forecast_known P F X n).stronglyMeasurable hi ((h.moment n).integrable one_le_two),
    h.centered n] with ω hw hz
  change P[fun ω => ⟪forecast P F X n ω,X n ω⟫ | F n] ω =
    ⟪forecast P F X n ω,P[X n | F n] ω⟫ at hw
  change P[X n | F n] ω = 0 at hz
  rw [hw,hz,inner_zero_right]

theorem Innovations.test_score (h : Innovations P F X) (hE : MeasurableSet[F n] E) :
    (∫ ω in E, ⟪X n ω,boundedTest P F X n ω⟫ ∂P) = ∫ ω in E, ‖X n ω‖ ∂P := by
  have he (ω : Ω) : ⟪X n ω,boundedTest P F X n ω⟫ =
      ‖X n ω‖ - ⟪forecast P F X n ω,X n ω⟫ := by
    rw [boundedTest, Pi.sub_apply, Function.comp_apply,inner_sub_right,unit_score,
      real_inner_comm]
  simp_rw [he]
  rw [integral_sub ((h.moment n).integrable one_le_two).norm.integrableOn
    (inner_integrable (forecast_moment P F X n) (h.moment n)).integrableOn,
    h.forecast_score hE,sub_zero]

theorem Innovations.score_lower (h : Innovations P F X) (hE : MeasurableSet[F n] E)
    (hb : ∀ᵐ ω ∂P, ω ∈ E → b ≤ P[fun u => |(X n u).re| | F n] ω) :
    b * P.real E ≤ ∫ ω in E, ⟪X n ω,boundedTest P F X n ω⟫ ∂P := by
  have hi := (h.moment n).integrable one_le_two
  have hu : Integrable (fun u => |(X n u).re|) P := (Complex.reCLM.integrable_comp hi).abs
  have hv : (fun _ => b) ≤ᵐ[P.restrict E] P[fun u => |(X n u).re| | F n] := by
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem (F.le n E hE)] with ω hw he
    exact hw he
  have he := integral_mono_ae (integrable_const b) integrable_condExp.integrableOn hv
  rw [setIntegral_condExp (F.le n) hu hE,setIntegral_const,smul_eq_mul,mul_comm] at he
  rw [h.test_score hE]
  exact he.trans (integral_mono hu.integrableOn hi.norm.integrableOn
    fun ω => Complex.abs_re_le_norm _)

end CQL.Avoidance
