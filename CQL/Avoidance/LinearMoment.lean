module

public import CQL.Avoidance.Physical

/-!
# Testing the vector innovation with a real-linear complex observation

Conditional centering follows on the pre-menu history by commuting
each coordinate projection with the Bochner conditional expectation.
This uses the actual second moments, even for deterministic rewards.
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

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include h hm
theorem noise_centered (n : ℕ) :
    P[noise D X β κ v₀ n | h.filtration n] =ᵐ[P] 0 := by
  let Z := noise D X β κ v₀ n
  have hZ := (noise_moment h hm n).integrable one_le_two
  have h₁ (i : D.ActiveClass) : (fun x => (P[Z | h.filtration n] x).1 i) =ᵐ[P] 0 := by
    let L : Pair D.ActiveClass →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Valuation D.ActiveClass) (Valuation D.ActiveClass))
    exact (L.comp_condExp_comm (m := h.filtration n) hZ).trans
      (h.choiceInnovation_moments n i).2.2.1
  have h₂ (i : D.ActiveClass) : (fun x => (P[Z | h.filtration n] x).2 i) =ᵐ[P] 0 := by
    let L : Pair D.ActiveClass →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Valuation D.ActiveClass) (Valuation D.ActiveClass))
    exact (L.comp_condExp_comm (m := h.filtration n) hZ).trans
      (h.rewardInnovation_moments hm n i).2.2.1
  filter_upwards [ae_all_iff.2 h₁, ae_all_iff.2 h₂] with x hx hy
  exact Prod.ext (funext hx) (funext hy)

theorem observed_innovations (L : Obs (Pair D.ActiveClass)) :
    Innovations P h.filtration (fun n => L ∘ noise D X β κ v₀ n) where
  known n := L.continuous.measurable.comp (noise_known h hm n)
  moment n := L.lipschitzWith.comp_memLp (map_zero L) (noise_moment h hm n)
  centered n := by
    have hi := (noise_moment h hm n).integrable one_le_two
    apply (L.comp_condExp_comm (m := h.filtration n) hi).symm.trans
    filter_upwards [noise_centered h hm n] with x hx
    rw [Function.comp_apply, hx, Pi.zero_apply, map_zero, Pi.zero_apply]

end CQL.Avoidance
