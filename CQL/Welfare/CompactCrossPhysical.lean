module

public import CQL.Welfare.CompactCross
public import CQL.Welfare.RobustComparison
import CQL.Math.PlanarPeriod
import CQL.Dynamics.SmoothFields

/-!
# The realized welfare order off the joint equilibrium

December 24, Main Corollary 2, E.2(iii) and F.3. We use A.5 for the
actual retained harmonic process. The only remaining input for the
realized order is exclusion of the joint equilibrium from its cluster set.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace CQL

/-- A nonconstant periodic solution excludes every joint equilibrium,
for any support and at every finite sensitivity. -/
theorem IsNonconstantJointOrbit.excludes {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
    (h : IsNonconstantJointOrbit T β K) {v} (hv : IsSVE T β v) :
    (v, propensity T β v) ∉ K := by
  obtain ⟨γ,P,hp,hγ,hper,hne,rfl⟩ := h
  have hl : LocallyLipschitzOn (jointStateDomain S) (jointDrift T β) := by
    intro z hz
    have hd : ContDiffAt ℝ 1 (jointDrift T β) z :=
      ((contDiffOn_jointDrift T β).contDiffAt ((isOpen_univ.prod
        (isOpen_positiveFrequencyDomain S)).mem_nhds
          ⟨mem_univ _,mem_positiveFrequencyDomain.mpr hz.2.1⟩)).of_le (by simp)
    obtain ⟨L,U,hU,hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  have reg := (periodic_solution_regular hl (γ := γ) (fun t => hγ.1 (mem_univ t))
    (fun t => (hγ.2 t (mem_univ t)).hasDerivAt univ_mem) hp hper hne).1
  rintro ⟨t,ht⟩
  have hm := hγ.1 (mem_univ t)
  apply reg t
  rw [ht] at hm ⊢
  exact (jointDrift_eq_zero_iff T β v ⟨_,hm.2⟩).mpr ⟨hv,rfl⟩

namespace Cycling.Robust
open Probability

universe a s w

variable {θ : Θ} {β : Sensitivity}

/-- Exclusion means absence even along a subsequence of the joint
observations. This is stronger than failure to converge to the point. -/
def EquilibriumExcluded (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ v, IsSVE D.reducedTree β v →
    ∀ᵐ x ∂P, (v, propensity D.reducedTree β v) ∉
      subsequentialLimits (jointObservationState D X κ v₀ x)

/-- E.2(iii)'s orbit conclusion supplies the new input, without any
restriction on the number of equilibria. -/
theorem SelectedOrbit.exclusion (h : SelectedOrbit.{a,s,w} θ β) :
    EquilibriumExcluded.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm v hv
  filter_upwards [h rel hs hm] with x hx
  exact hx.excludes hv

/-- The equilibrium is fixed before sampling. The comparison holds on
a full-measure event whenever its joint point is absent from the limit set. -/
def WelfareOffEquilibrium (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∃ v, IsSVE D.reducedTree β v ∧ (∀ u, IsSVE D.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P, (v, propensity D.reducedTree β v) ∉
        subsequentialLimits (jointObservationState D X κ v₀ x) →
        let r := CQL.realizedWelfare (fun k => reward X k x)
        let W := welfare D.reducedTree (logitProfile D.reducedTree.support β v)
        liminf r atTop < W ∧ W < limsup r atTop ∧
          limsup r atTop < θ.avoid ∧ θ.avoid < coarseWelfare D.reducedTree

theorem order_off_equilibrium (hg : θ.Good) (hb : 0 < β) (hu : ∃! V, IsSVE θ.tree β V) :
    WelfareOffEquilibrium.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  obtain ⟨v,hv,huniq⟩ := (rel.unique_sve_iff β).mpr hu
  refine ⟨v,hv,huniq,?_⟩
  filter_upwards [hs.welfareAccumulation hm, hs.jointLimitSet hm] with x hx hK
  exact chain_limit_order hg hb rel hx hK.2.2.2.2.2 hu hv

/-- One common relative neighborhood and positive threshold, independent
of the priors and admissible objective laws. -/
theorem uniform_off_equilibrium :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧ Ceiling.{a,s,w} θ β ∧
        WelfareOffEquilibrium.{a,s,w} θ β := by
  obtain ⟨V,hV,hplus,b,hb,huniq⟩ := uniform_uniqueness
  refine ⟨V ∩ {θ | θ.Good}, hV.inter Θ.isOpen_good, ⟨hplus,Θ.good_plus⟩,
    b,hb,fun θ hθ β hβ => ?_⟩
  have hu := huniq θ hθ.1 β hβ
  exact ⟨hu, ceiling_of_good hθ.2 β, order_off_equilibrium hθ.2 (hb.trans_le hβ) hu⟩

theorem welfare_order_of_exclusion (h : WelfareOffEquilibrium.{a,s,w} θ β)
    (he : EquilibriumExcluded.{a,s,w} θ β) : WelfareOrder.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  obtain ⟨v,hv,hu,hord⟩ := h rel hs hm
  refine ⟨v,hv,hu,?_⟩
  filter_upwards [hord, he rel hs hm v hv] with x hx hK
  exact hx hK

/-- This reduction does not prove that the equilibrium is almost surely
absent from the set of joint subsequential limits. -/
theorem uniform_order_of_exclusion
    (he : ∃ V : Set Θ, IsOpen V ∧ plus ∈ V ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ V, ∀ β ≥ c, EquilibriumExcluded.{a,s,w} θ β) :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, (∃! v, IsSVE θ.tree β v) ∧ WelfareOrder.{a,s,w} θ β := by
  obtain ⟨V,hV,hplus,c,_,hex⟩ := he
  obtain ⟨U,hU,hplus',b,hb,hord⟩ := uniform_off_equilibrium.{a,s,w}
  refine ⟨U ∩ V,hU.inter hV,⟨hplus',hplus⟩,max b c,hb.trans_le (le_max_left _ _),
    fun θ hθ β hβ => ?_⟩
  obtain ⟨hu,_,ho⟩ := hord θ hθ.1 β (le_trans (le_max_left _ _) hβ)
  exact ⟨hu,welfare_order_of_exclusion ho (hex θ hθ.2 β (le_trans (le_max_right _ _) hβ))⟩

end Cycling.Robust
end CQL
