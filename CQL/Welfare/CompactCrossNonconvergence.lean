module

public import CQL.Welfare.CompactCrossSource
public import CQL.Welfare.CompactCrossPhysical

/-!
# Realized welfare reduced to nonconvergence at the single joint point

December 24, Main Corollary 2, E.2 step 5 and F.3. We use A.5 and
compact containment together with the E.2(i) nonlinear source. Neither
selection of a periodic orbit nor an exclusion of subsequential visits
is needed as a premise for the final reduction.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace CQL.Cycling.Robust
open Probability

universe a s w

variable {θ : Θ} {β : Sensitivity}

/-- Accumulation at the specified joint equilibrium and convergence to
it agree almost surely, with all retained coordinates in the same order. -/
theorem ae_joint_mem_iff_tendsto
    {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ} {v : Valuation D.ActiveClass} {ε : ℝ}
    (h : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE D.reducedTree β v)
    (hr : RepellingLevel (θ.field β) (shares β (v ∘ e.symm)) ε) :
    ∀ᵐ x ∂P, (v, propensity D.reducedTree β v) ∈
      subsequentialLimits (jointObservationState D X κ v₀ x) ↔
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v, propensity D.reducedTree β v)) := by
  filter_upwards [hs.jointLimitSet hm, hs.compact_joint_path hm] with x hx hK
  obtain ⟨hn,hc,_,hd,hi,hchain⟩ := hx
  obtain ⟨K,hk,_,_,hy⟩ := hK
  exact joint_mem_iff_tendsto h hv hr ⟨hn,hc,hd,hi,hchain⟩ hk hy

/-- Only convergence to the specified equilibrium needs to be ruled out.
The probability-one assertion is made for each fixed model and prior. -/
def EquilibriumNonconvergence (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ v, IsSVE D.reducedTree β v →
    ∀ᵐ x ∂P, ¬ Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v, propensity D.reducedTree β v))

theorem EquilibriumExcluded.nonconvergence (h : EquilibriumExcluded.{a,s,w} θ β) :
    EquilibriumNonconvergence.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm v hv
  filter_upwards [h rel hs hm v hv] with x hx
  exact fun ht => hx ⟨id,strictMono_id,ht⟩

theorem EquilibriumNonconvergence.exclusion
    (h : EquilibriumNonconvergence.{a,s,w} θ β)
    (hr : ∀ V, IsSVE θ.tree β V → SourceInstability θ β V) :
    EquilibriumExcluded.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm v hv
  obtain ⟨ε,hε⟩ := (hr _ ((rel.sve_iff β v).mp hv)).repelling
  filter_upwards [h rel hs hm v hv, ae_joint_mem_iff_tendsto rel hs hm hv hε] with x hx hx'
  exact fun hmem => hx (hx'.mp hmem)

/-- The single-root nonconvergence input, when available, suffices on
a common tail for the full welfare order with the primitive benchmarks. -/
theorem uniform_order_of_nonconvergence
    (h : ∃ V : Set Θ, IsOpen V ∧ plus ∈ V ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ V, ∀ β ≥ c, EquilibriumNonconvergence.{a,s,w} θ β) :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, (∃! v, IsSVE θ.tree β v) ∧ WelfareOrder.{a,s,w} θ β := by
  apply uniform_order_of_exclusion.{a,s,w}
  obtain ⟨V,hV,hplus,c,_,hn⟩ := h
  obtain ⟨U,hU,hplus',b,hb,hsrc⟩ := uniform_source_instability
  exact ⟨U ∩ V,hU.inter hV,⟨hplus',hplus⟩,max b c,hb.trans_le (le_max_left _ _),
    fun θ hθ β hβ => EquilibriumNonconvergence.exclusion.{a,s,w}
      (hn θ hθ.2 β (le_trans (le_max_right _ _) hβ))
      (hsrc θ hθ.1 β (le_trans (le_max_left _ _) hβ)).2⟩

end CQL.Cycling.Robust
