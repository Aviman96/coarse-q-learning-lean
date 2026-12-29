module

public import CQL.Welfare.RobustPhysical
import Mathlib.Tactic.Linarith

/-!
# The remaining dynamical premise in the welfare ordering

Main Corollary 2, its persistent gap, and F.3 (24 December 2026,
lines 1197–1221 and 6280–6353). The high-sensitivity comparison is
derived here from the orbit-selection clause of E.2(iii). The upper
bound and strict loss relative to the oracle are unconditional.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace CQL.Cycling.Robust
open Probability

universe a s w

/-- Precisely the almost-sure orbit-selection part of E.2(iii). -/
def SelectedOrbit (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ᵐ x ∂P, IsNonconstantJointOrbit D.reducedTree β
      (subsequentialLimits (jointObservationState D X κ v₀ x))

/-- The order on the fixed support, with the tree's own benchmarks. -/
def WelfareOrder (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∃ v, IsSVE D.reducedTree β v ∧ (∀ u, IsSVE D.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P, let r := CQL.realizedWelfare (fun k => reward X k x)
               let W := welfare D.reducedTree (logitProfile D.reducedTree.support β v)
               liminf r atTop < W ∧ W < limsup r atTop ∧
                 limsup r atTop < θ.avoid ∧ θ.avoid < coarseWelfare D.reducedTree

theorem welfare_order_of_selection {θ : Θ} {β : Sensitivity}
    (h : WelfareOnPeriodicLimits.{a,s,w} θ β) (ho : SelectedOrbit.{a,s,w} θ β) :
    WelfareOrder.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  obtain ⟨v,hv,hu,hord⟩ := h rel hs hm
  refine ⟨v,hv,hu,?_⟩
  filter_upwards [hord, ho rel hs hm] with x hx hK
  exact hx hK

/-- Intersect the two neighborhoods and take the maximum of the two
thresholds before quantifying over the table and reward process. -/
theorem uniform_order_of_selection
    (ho : ∃ V : Set Θ, IsOpen V ∧ plus ∈ V ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ V, ∀ β ≥ c, SelectedOrbit.{a,s,w} θ β) :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, (∃! v, IsSVE θ.tree β v) ∧ WelfareOrder.{a,s,w} θ β := by
  obtain ⟨V,hV,hplus,c,hc,hsel⟩ := ho
  obtain ⟨U,hU,hplus',b,hb,hord⟩ := uniform_order.{a,s,w}
  refine ⟨U ∩ V,hU.inter hV,⟨hplus',hplus⟩,max b c,hb.trans_le (le_max_left _ _),
    fun θ hθ β hβ => ?_⟩
  obtain ⟨hu,_,ho'⟩ := hord θ hθ.1 β (le_trans (le_max_left _ _) hβ)
  exact ⟨hu,welfare_order_of_selection ho' (hsel θ hθ.2 β (le_trans (le_max_right _ _) hβ))⟩

variable {A I Ω : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [MeasurableSpace A] [MeasurableSpace I] [MeasurableSpace Ω]
  {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
  {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ} {β : Sensitivity}

/-- One fixed gap below the oracle, including the zero-sensitivity endpoint.
The strict inequality holds separately at every sensitivity and prior. -/
theorem plus_gap (rel : TableRelabel D.reducedTree plus.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    plus.avoid = 19/75 ∧ coarseWelfare D.reducedTree = 7/12 ∧
      ∀ᵐ x ∂P, let y := CQL.realizedWelfare (fun k => reward X k x)
               limsup y atTop < 19/75 ∧
               33/100 < coarseWelfare D.reducedTree - limsup y atTop := by
  obtain ⟨h₁,h₂,_⟩ := Θ.plus_values
  have hc := rel.coarse_eq.trans h₂
  refine ⟨h₁,hc,?_⟩
  filter_upwards [ceiling_of_good Θ.good_plus β rel hs hm] with x hx
  have hl := hx.1.trans_eq h₁
  exact ⟨hl, by rw [hc]; linarith only [hl]⟩

theorem plus_order {A' : Type a} {I' : Type s} [Fintype A'] [DecidableEq A'] [Fintype I']
    [DecidableEq I'] [MeasurableSpace A'] [MeasurableSpace I'] {Ω' : Type w} [MeasurableSpace Ω']
    {D' : ObjectiveModel A' I'} {e' : D'.ActiveClass ≃ Classes} {R' : RewardLaws A'}
    {X' : Draws Ω' A' I'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {κ' : Prior I'} {v₀' : Valuation I'}
    (h : WelfareOrder.{a,s,w} plus β) (rel : TableRelabel D'.reducedTree plus.tree e')
    (hs : ObjectiveSampling D' R' X' P' β κ' v₀') (hm : RewardMoments D' R' M₂) :
    ∃ v, IsSVE D'.reducedTree β v ∧ (∀ u, IsSVE D'.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P', let y := CQL.realizedWelfare (fun k => reward X' k x)
                let W := welfare D'.reducedTree (logitProfile D'.reducedTree.support β v)
                liminf y atTop < W ∧ W < limsup y atTop ∧
                limsup y atTop < 19/75 ∧ (19:ℝ)/75 < 7/12 ∧
                33/100 < coarseWelfare D'.reducedTree - limsup y atTop := by
  obtain ⟨v,hv,hu,hw⟩ := h rel hs hm
  refine ⟨v,hv,hu,?_⟩
  filter_upwards [hw, (plus_gap rel hs hm).2.2] with x h₁ h₂
  exact ⟨h₁.1,h₁.2.1,h₂.1,by norm_num,h₂.2⟩

end CQL.Cycling.Robust
