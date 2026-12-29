module

public import CQL.Welfare.RelabeledOrbits
public import CQL.Welfare.RobustOrbit
public import CQL.Examples.RobustUnique

/-!
# Realized welfare on the perturbed three-menu support

December 24, Main Corollary 2 and F.3. The ceiling follows from the actual
harmonic process for every finite nonnegative sensitivity. The comparison
with equilibrium is reduced to just the nonconstant periodic conclusion
of E.2(iii) on the same retained process. That conclusion is kept explicit.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace CQL

/-- A single nonconstant periodic orbit of the genuine joint field.
No phase, period or orbit is fixed in advance of the observations. -/
def IsNonconstantJointOrbit {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (K : Set (Valuation S × Valuation S)) : Prop :=
  ∃ (γ : ℝ → Valuation S × Valuation S) (P : ℝ), 0 < P ∧ IsJointTrajectoryOn T β γ univ ∧
    Function.Periodic γ P ∧ (∃ t s, γ t ≠ γ s) ∧ range γ = K

namespace Cycling.Robust

variable {S : Type*} [Fintype S] [DecidableEq S]
  {θ : Θ} {β : Sensitivity} {U : ReducedTree S} {e : S ≃ Classes}
  {K : Set (Valuation S × Valuation S)}
  {y : ℕ → Valuation S × Valuation S} {r : ℕ → ℝ}

theorem periodic_image (h : TableRelabel U θ.tree e) (hK : IsNonconstantJointOrbit U β K) :
    PeriodicLimit θ β (TableRelabel.state e '' K) := by
  obtain ⟨γ,P,hp,hγ,hper,⟨t,s,hne⟩,rfl⟩ := hK
  exact ⟨_,P,hp,h.complete_trajectory hγ,fun u => congrArg (TableRelabel.state e) (hper u),
    ⟨t,s,fun he => hne (TableRelabel.state_injective e he)⟩, range_comp _ _⟩

theorem limit_ceiling (hg : θ.Good) (h : TableRelabel U θ.tree e)
    (hy : WelfareAccumulation U β y r) :
    limsup r atTop < θ.avoid ∧ θ.avoid < coarseWelfare U := by
  have hk := h.compact_orbits
    (HasCompactJointOrbits.of_invariant hy.compact hy.subset_domain hy.invariant)
  obtain ⟨p,hp,he⟩ := hy.maximum.1
  refine ⟨?_, h.coarse_eq.symm ▸ θ.avoid_lt_coarse hg.1 hg.2.1⟩
  have hlo := θ.welfare_lt_avoid hg hk (mem_image_of_mem _ hp)
  rwa [TableRelabel.statistic_eq, he] at hlo

/-- Pathwise part of F.3, without any requirement that the selected period
is least or that a cycle is selected with positive probability. -/
theorem limit_order (hg : θ.Good) (h : TableRelabel U θ.tree e)
    (hy : WelfareAccumulation U β y r) (ho : IsNonconstantJointOrbit U β (subsequentialLimits y))
    (hu : ∃! V, IsSVE θ.tree β V) {v : Valuation S} (hv : IsSVE U β v) :
    liminf r atTop < welfare U (logitProfile U.support β v) ∧
      welfare U (logitProfile U.support β v) < limsup r atTop ∧
      limsup r atTop < θ.avoid ∧ θ.avoid < coarseWelfare U := by
  have hk := h.compact_orbits
    (HasCompactJointOrbits.of_invariant hy.compact hy.subset_domain hy.invariant)
  have he := (h.sve_iff β v).mp hv
  obtain ⟨⟨p,hp,hlo⟩, q,hq,hhi⟩ :=
    θ.periodic_straddle hg.1 hk (periodic_image h ho) he (fun _ hz => hu.unique hz he)
  have low := mem_image_of_mem welfareStatistic hp
  have high := mem_image_of_mem welfareStatistic hq
  rw [TableRelabel.welfare_image] at low high
  rw [h.logit_welfare_eq]
  exact ⟨lt_of_le_of_lt (hy.minimum.2 low) hlo, lt_of_lt_of_le hhi (hy.maximum.2 high),
    limit_ceiling hg h hy⟩

open Probability

universe a s w

/-- Uniform in the fixed-support table and all the remaining primitives,
with the almost-sure quantifier inside the choice of physical process. -/
def Ceiling (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∀ᵐ x ∂P, limsup (CQL.realizedWelfare (fun k => reward X k x)) atTop < θ.avoid ∧
      θ.avoid < coarseWelfare D.reducedTree

theorem ceiling_of_good (hg : θ.Good) (β : Sensitivity) : Ceiling.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ h hs hm
  filter_upwards [hs.welfareAccumulation hm] with x hx
  exact limit_ceiling hg h hx

theorem uniform_ceiling :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∀ θ ∈ U, ∀ β, Ceiling.{a,s,w} θ β :=
  ⟨{θ | θ.Good}, Θ.isOpen_good, Θ.good_plus, fun _ hg => ceiling_of_good hg⟩

/-- The order on any physical trajectory whose limiting orbit satisfies the
specified part of E.2. The unique equilibrium is fixed before sampling. -/
def WelfareOnPeriodicLimits (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {S : Type s} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
    TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    ∃ v, IsSVE D.reducedTree β v ∧ (∀ u, IsSVE D.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P, IsNonconstantJointOrbit D.reducedTree β
        (subsequentialLimits (jointObservationState D X κ v₀ x)) →
        let r := CQL.realizedWelfare (fun k => reward X k x)
        let W := welfare D.reducedTree (logitProfile D.reducedTree.support β v)
        liminf r atTop < W ∧ W < limsup r atTop ∧
          limsup r atTop < θ.avoid ∧ θ.avoid < coarseWelfare D.reducedTree

theorem order_of_unique (hg : θ.Good) (hu : ∃! V, IsSVE θ.tree β V) :
    WelfareOnPeriodicLimits.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ h hs hm
  obtain ⟨v,hv,huniq⟩ := (h.unique_sve_iff β).mpr hu
  refine ⟨v,hv,huniq,?_⟩
  filter_upwards [hs.welfareAccumulation hm] with x hx
  exact fun ho => limit_order hg h hx ho hu hv

/-- A common relative neighborhood and finite positive threshold give
unconditional uniqueness and both upper bounds, with the remaining two
comparisons on any path in the full-measure set having a periodic limit. -/
theorem uniform_order :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧ Ceiling.{a,s,w} θ β ∧
        WelfareOnPeriodicLimits.{a,s,w} θ β := by
  obtain ⟨V,hV,hplus,b,hb,huniq⟩ := uniform_uniqueness
  refine ⟨V ∩ {θ | θ.Good}, hV.inter Θ.isOpen_good, ⟨hplus,Θ.good_plus⟩,
    b,hb,fun θ hθ β hβ => ?_⟩
  have hu := huniq θ hθ.1 β hβ
  exact ⟨hu, ceiling_of_good hθ.2 β, order_of_unique hθ.2 hu⟩

end Cycling.Robust

end CQL
