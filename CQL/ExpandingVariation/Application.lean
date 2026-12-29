module

public import CQL.ExpandingVariation.Covariance
public import CQL.ExpandingVariation.Tail
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # The expanding variation calculation with physical rewards -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Probability Avoidance GenericSelection MeasureTheory Filter Set
open scoped Topology

theorem derivative_range {I : Type*} [Fintype I] [DecidableEq I]
    (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    let m := fun w : Pair I => prediction T β (w.2/w.1)
    let p := stationary T β v
    DifferentiableAt ℝ m p ∧ (∀ x, fderiv ℝ m p x = derivative T β v x + x) ∧
      LinearMap.range (fderiv ℝ m p).toLinearMap ≤ differences T := by
  intro m p
  have he : m = sufficientDrift T β + id := by
    funext w
    change prediction T β (w.2/w.1) = prediction T β (w.2/w.1) - w + w
    rw [sub_add_cancel]
  have hd := ((stationary_smooth T β v).differentiableAt
    (by simp)).hasFDerivAt.add (hasFDerivAt_id p)
  rw [← he] at hd
  have hs (x) : fderiv ℝ m p x = derivative T β v x + x := by rw [hd.fderiv]; rfl
  refine ⟨hd.differentiableAt,hs,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (hs x).symm ▸ quotient T β v x

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The probability of a supported pair and a Borel reward event at
the full history before the menu. It is the product of the pair
probability and a fixed kernel, for each date and event. -/
theorem conditional_law (h : ObjectiveSampling D R X P β κ v₀) (n : ℕ)
    (j : Incidence D.reducedTree.support) {B : Set ℝ} (hB : MeasurableSet B) :
    let c := observed D X n ⁻¹' incidenceCell (D.originalMenu j.1.val) j.2.val.val
    P[c.indicator ((B.indicator (fun _ => (1:ℝ))) ∘ reward X n) | beforeMenu X n] =ᵐ[P]
      fun x => weights D.reducedTree β (retainedValue D X κ v₀ n x) j * (law D R j).real B := by
  let g := B.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hB
  have hi (a : A) : Integrable g (R.law a) := by
    let := R.probability a
    exact (integrable_const (1:ℝ)).indicator hB
  have hp := (h.selectedRewardTest n g hg hi).1
  refine (h.incidence_condExp n _ _ hg hp).trans (.of_forall fun x => ?_)
  dsimp only
  rw [mass,original_logit _ _ j.2.property]
  change _ * (∫ r, B.indicator (fun _ => (1:ℝ)) r ∂law D R j) = _
  rw [integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem physical (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    let W := physicalState D X κ v₀
    let U := noise D X β κ v₀
    (∀ n, P[U n | beforeMenu X n] =ᵐ[P] 0) ∧
    ∀ᵐ x ∂P, ∀ n : ℕ,
      let m := prediction D.reducedTree β ((W n x).2/(W n x).1)
      (∃ i : D.ActiveClass, X.choice n x = i.val ∧ U n x = outcome i (reward X n x) - m) ∧
      W (n+1) x = W n x + (1 / (priorMass (retainedPrior D κ) + n + 1)) •
        (m - W n x + U n x) := by
  refine ⟨noise_centered h hm,?_⟩
  filter_upwards [h.activeBoundednessAndSampling hm] with x hx n
  let i : D.ActiveClass := ⟨X.choice n x,hx.1 n⟩
  refine ⟨⟨i,rfl,?_⟩,recursion D X β κ v₀ x n⟩
  rw [physical_ratio,choice_eq i n rfl]

end CQL.ExpandingVariation
