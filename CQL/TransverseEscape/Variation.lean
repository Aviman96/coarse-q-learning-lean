module

public import CQL.TransverseEscape.VariationCell
public import CQL.TransverseEscape.VariationMoments
import Mathlib.Tactic.Linarith

/-!
# Local conditional variation for the physical innovation

December 24, Appendix A, lines 2553–2583 and 2603–2605. On each date
conditional Jensen applied to the signed vector on one incidence gives
a squared weight in the lower bound. Positivity on a neighborhood suffices.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

namespace Variation

theorem indicator_lower {Ω E F : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Ω → E →L[ℝ] F} {K : ℝ} {U : Ω → E} {s : Set Ω}
    (hm : m ≤ mΩ) (ha : StronglyMeasurable[m] A) (hk : ∀ x, ‖A x‖ ≤ K)
    (hu : MemLp U 2 P) (hs : MeasurableSet s) :
    ∀ᵐ x ∂P, ‖A x (P[s.indicator U | m] x)‖^2 ≤
      P[fun a => ‖A a (U a)‖^2 | m] x := by
  let V := fun x => A x (s.indicator U x)
  have hi := hu.indicator hs.nullMeasurableSet
  have hv : MemLp V 2 P := image_moment hm ha hk hi
  have hw := image_moment hm ha hk hu
  have hb : (fun x => ‖V x‖^2) ≤ᵐ[P] fun x => ‖A x (U x)‖^2 := by
    refine .of_forall fun x => ?_
    by_cases h : x ∈ s <;> simp [V,h]
  have hj := (jensen_sq hv m).trans
    (condExp_mono hv.norm.integrable_sq hw.norm.integrable_sq hb)
  filter_upwards [hj,image_condExp hm ha hk hi] with x hx he
  rw [← he]
  exact hx

end Variation

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {v : Valuation D.ActiveClass} {K : ℝ}

/-- The conditional second moment is positive on a fixed ball for every
date. The upper bounds and conditional centering hold on all histories. -/
theorem physical_variation (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE D.reducedTree β v) (he : expanding D.reducedTree β v)
    (e : plus (derivative D.reducedTree β v) ≃L[ℝ] E)
    (L : Pair D.ActiveClass → Pair D.ActiveClass →L[ℝ] E)
    (hL : Continuous L) (hK : ∀ w, ‖L w‖ ≤ K)
    (hp : ∀ u, L (stationary D.reducedTree β v) u = e (project (derivative D.reducedTree β v) u)) :
    let W := physicalState D X κ v₀
    let U := noise D X β κ v₀
    let Y := fun k x => L (W k x) (U k x)
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
      MomentBounds P (beforeMenu X k) (beforeMenu X (k+1)) (U k) C ∧
      MomentBounds P (beforeMenu X k) (beforeMenu X (k+1)) (Y k) C ∧
      ∀ᵐ x ∂P, dist (W k x) (stationary D.reducedTree β v) < r →
        c ≤ P[fun a => ‖Y k a‖^2 | beforeMenu X k] x := by
  intro W U Y
  obtain ⟨j,r,c,hr,hc,hj⟩ := Variation.local_cell hv he e L hL hp
  obtain ⟨C,g,hC,_,_,_,hu⟩ := uniform_tails h hm
  let C' := 1 + C + K^2 * C
  have hk : 0 ≤ K^2 * C := mul_nonneg (sq_nonneg K) hC
  refine ⟨r,c,C',hr,hc,by unfold C'; positivity,fun k => ?_⟩
  have hU : MomentBounds P (beforeMenu X k) (beforeMenu X (k+1)) (U k) C :=
    ⟨noise_known h hm k,noise_moment h hm k,noise_centered h hm k,(hu k).1⟩
  let A := fun x => L (W k x)
  have ha : StronglyMeasurable[beforeMenu X k] A :=
    hL.comp_stronglyMeasurable (state_known h k).stronglyMeasurable
  have hb : ∀ x, ‖A x‖ ≤ K := fun _ => hK _
  have hY := hU.image (h.beforeMenu_le k) (h.filtration.mono (Nat.le_succ k)) ha hb
  refine ⟨hU.mono (by unfold C'; linarith),hY.mono (by unfold C'; linarith),?_⟩
  have hs := Variation.indicator_lower (h.beforeMenu_le k) ha hb hU.moment
    (Variation.measurable_cell h k j)
  filter_upwards [hs,Variation.conditional_cell h hm k j] with x hx he'
  intro hdist
  have hvx := hj (W k x) hdist
  unfold Variation.cellValue at hvx
  rw [physical_ratio] at hvx
  rw [he'] at hx
  exact hvx.trans hx

end CQL.TransverseEscape
