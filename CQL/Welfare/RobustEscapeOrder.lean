module

public import CQL.Probability.EscapeNonconvergence
public import CQL.Examples.RobustObservedLimits
import CQL.Probability.CalendarCalibration

/-!
# Observable nonconvergence and welfare for the robust three-menu family

December 24, Main Theorem 7(iii), E.2(iii), Main Corollary 2 and F.3.
Avoidance and compact-chain straddling suffice for the welfare comparison.
This proof does not assert that the entire limit set is one periodic orbit.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust
open Probability

universe a s w

/-- Two observable blocks and the marginal propensities, for every
physical realization of the retained table with the maintained law. -/
def PhysicalVariation (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ᵐ x ∂P, ObservableVariation D.reducedTree β (jointObservationState D X κ v₀ x)

theorem EquilibriumNonconvergence.variation {θ : Θ} {β : Sensitivity}
    (h : EquilibriumNonconvergence.{a,s,w} θ β) (hg : θ.Good) (hb : 0 < β)
    (hu : ∃! V, IsSVE θ.tree β V) : PhysicalVariation.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  obtain ⟨v,hv,huniq⟩ := (rel.unique_sve_iff β).mpr hu
  filter_upwards [h rel hs hm v hv, hs.pathCalibration hm,
    variation_of_no_joint_limit rel hg.2.2.1 hg.2.2.2.1 hb hs hm] with x hex hcal hvar
  apply hvar
  rintro ⟨z,hz⟩
  have hc := hcal.2 z.1 hz.fst_nhds
  have hlim := hz.fst_nhds.prodMk_nhds hc.2.2.1
  rw [huniq _ hc.1] at hlim
  exact hex hlim

/-- The equilibrium, source, avoidance, observable variation and all four
welfare comparisons share a single neighborhood and inclusive tail. -/
theorem uniform_escape_order :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ U, ∀ β ≥ c,
        (∃! V, IsSVE θ.tree β V) ∧
        (∀ V, IsSVE θ.tree β V → SourceInstability θ β V) ∧
        EquilibriumExcluded.{a,s,w} θ β ∧
        PhysicalVariation.{a,s,w} θ β ∧ WelfareOrder.{a,s,w} θ β := by
  obtain ⟨U,hU,hplus,b,hb,hsrc⟩ := uniform_source_instability
  obtain ⟨V,hV,hplus',c,_,hn⟩ := uniform_equilibrium_nonconvergence.{a,s,w}
  refine ⟨U ∩ V ∩ {θ | θ.Good},(hU.inter hV).inter Θ.isOpen_good,
    ⟨⟨hplus,hplus'⟩,Θ.good_plus⟩, max b c, hb.trans_le (le_max_left _ _), ?_⟩
  intro θ hθ β hβ
  have hp := hb.trans_le (le_trans (le_max_left _ _) hβ)
  have hg : θ.Good := hθ.2
  obtain ⟨hu,hs⟩ := hsrc θ hθ.1.1 β (le_trans (le_max_left _ _) hβ)
  have he : EquilibriumNonconvergence.{a,s,w} θ β := hn θ hθ.1.2 β (le_trans (le_max_right _ _) hβ)
  have hx : EquilibriumExcluded.{a,s,w} θ β := he.exclusion hs
  exact ⟨hu,hs,hx,he.variation hg hp hu,
    welfare_order_of_exclusion (order_off_equilibrium hg hp hu) hx⟩

/-- F.3 with the primitive benchmarks of each perturbed tree. -/
theorem uniform_welfare_order :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ U, ∀ β ≥ c, (∃! V, IsSVE θ.tree β V) ∧ WelfareOrder.{a,s,w} θ β :=
  uniform_order_of_nonconvergence uniform_equilibrium_nonconvergence

/-- Main Corollary 2, at ε = 1/100. All inequalities and both forms of
observable variation hold on one event for each fixed model and prior. -/
theorem plus_welfare_variation :
    ∃ c : Sensitivity, 0 < c ∧ ∀ β ≥ c,
    ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
      [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
      {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
      {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
      {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
      TableRelabel D.reducedTree plus.tree e →
      ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
      ∃ v, IsSVE D.reducedTree β v ∧ (∀ u, IsSVE D.reducedTree β u → u = v) ∧
        ∀ᵐ x ∂P, let y := CQL.realizedWelfare (fun k => reward X k x)
                  let W := welfare D.reducedTree (logitProfile D.reducedTree.support β v)
                  ObservableVariation D.reducedTree β (jointObservationState D X κ v₀ x) ∧
                  liminf y atTop < W ∧ W < limsup y atTop ∧
                  limsup y atTop < 19/75 ∧ (19:ℝ)/75 < 7/12 ∧
                  33/100 < coarseWelfare D.reducedTree - limsup y atTop := by
  obtain ⟨_,_,hp,c,hc,h⟩ := uniform_escape_order.{a,s,w}
  refine ⟨c,hc,?_⟩
  intro β hβ A S _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  obtain ⟨_,_,_,hvar,ho⟩ := h plus hp β hβ
  obtain ⟨v,hv,hu,hord⟩ := plus_order ho rel hs hm
  refine ⟨v,hv,hu,?_⟩
  filter_upwards [hvar rel hs hm, hord] with x hx hy using ⟨hx,hy⟩

end CQL.Cycling.Robust
