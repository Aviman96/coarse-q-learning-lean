module

public import CQL.PolicyLaws.Sampling
import Mathlib.Tactic.Ring

/-!
# Exact marginal law of the first observation

The physical market samples a product via the state and menu. In particular
the brand probability for a given state includes the state's probability.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
namespace CQL.Prominence.PolicyLaw
open Probability

def brandPayoff : ProductArm → ℝ := Sum.elim market.product (fun _ => 0)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Draws Ω ProductArm State} {p : Rule 3}

theorem first_expectation (h : Samples p X P) (f : ProductArm → ℝ) :
    (∫ x, f (X.arm 0 x) ∂P) =
      (mean fun i => f (.inl i) * finiteSales market p 0 0 i) +
        f (.inr 0) * competitorShare market p 0 0 +
        f (.inr 1) * outsideShare market p 0 0 := by
  unfold Samples at h
  calc
    _ = ∫ x, (P[fun y => f (X.arm 0 y) | beforeMenu X 0]) x ∂P :=
      (integral_condExp (h.beforeMenu_le 0)).symm
    _ = ∫ _ : Ω, armExpectation (physical p) 0 start f ∂P :=
      integral_congr_ae (h.arm_condExp 0 f)
    _ = _ := by
      rw [integral_const,probReal_univ,one_smul]
      exact Physical.expected_arm market p (uniformKernel Physical.classOf) 0 0 f

theorem first_probability (h : Samples p X P) (i : Fin 3) :
    P.real {x | X.arm 0 x = .inl i} = brandProbability p i := by
  have hm : MeasurableSet {x | X.arm 0 x = .inl i} := by
    unfold Samples at h
    let := h.armDiscrete
    exact h.armMeasurable 0 (measurableSet_singleton _)
  have he : ({x | X.arm 0 x = .inl i} : Set Ω).indicator (1 : Ω → ℝ) =
      fun x => Physical.armIndicator (.inl i) (X.arm 0 x) := by
    funext x
    simp [Set.indicator, Physical.armIndicator]
  rw [← integral_indicator_one hm,he,first_expectation h,brandProbability,state_brand_mass]
  simp [Physical.armIndicator,ite_mul,mean,finiteSales]

theorem observation_moment (h : Samples p X P) {n : ℕ} (hn : 0 < n) :
    (∫ x, brandPayoff (X.arm 0 x) ^ n ∂P) = moment p n := by
  rw [first_expectation h (fun a => brandPayoff a ^ n)]
  simp only [brandPayoff,Sum.elim_inl,Sum.elim_inr,zero_pow hn.ne',zero_mul,add_zero,
    mean,Finset.sum_div,moment,brandProbability,state_brand_mass,finiteSales]
  exact Finset.sum_congr rfl fun _ _ => by ring

end CQL.Prominence.PolicyLaw
