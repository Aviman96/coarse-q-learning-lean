module

public import CQL.Equilibrium.SingletonShareMargin
public import CQL.Equilibrium.SingletonUnequalLimit
public import CQL.Dynamics.HighSingletonSelection
public import CQL.Probability.HighSingleton

/-! Proposition D.13(i), Appendix pp. 79–80. At both strict cutoffs the
selected joint limit has every available entry positive. -/
@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- The selected D.4 profiles in D.13(i) share a fixed physical limit and give
positive probability to each available class on every supported row. -/
theorem near_full_limit (full : FullMonotone T) (two : 2 ≤ Fintype.card S) (hc : 0 < shareMargin T) {z : ℝ}
    (hz : max (cutoff T (full.assumptions T two)) (2*magnitude T/shareMargin T) < z) :
    ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
      (∀ β u, IsSVE (shift T z) β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
      Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
      IsVE (shift T z) v q ∧ (∀ i j, v i = v j) ∧ ∀ ω s, s ∈ ω.val → 0 < q.val ω s := by
  obtain ⟨hd,hc'⟩ := max_lt_iff.mp hz
  let h := full.assumptions T two
  obtain ⟨path,v,q,unique,hv,hq,ve,_⟩ := selected_limit T h hd
  have equal := all_equal_near T full two hc hc' ve
  refine ⟨path,v,q,unique,hv,hq,ve,equal,?_⟩
  intro ω s hs
  by_contra! hzero
  let b : ℕ → Sensitivity := fun n => n
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨j,gap⟩ := mass_gap_of_zero_limit T h full (hq.comp hb) ω s hs (le_antisymm hzero (q.nonneg ω s))
  exact (equal j s).not_lt (reversed_of_unequal_gap T h hc hc' ve gap)

/-- The same D.13 threshold supplies D.4's finite-stage uniqueness and global stability. -/
theorem near_global (full : FullMonotone T) (two : 2 ≤ Fintype.card S) {z : ℝ}
    (hz : max (cutoff T (full.assumptions T two)) (2*magnitude T/shareMargin T) < z) (β : Sensitivity) :
    ∃ p : Valuation S, IsSVE (shift T z) β p ∧ (∀ v, IsSVE (shift T z) β v → v = p) ∧
      GloballyAsymptoticallyStable Set.univ (IsNormalizedTrajectoryOn (shift T z) β) p ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn (shift T z) β)
        (p,propensity (shift T z) β p) := globalStability T (full.assumptions T two) (max_lt_iff.mp hz).1 β

end CQL.HighSingleton

namespace CQL.Probability
open CQL.HighSingleton
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The maintained physical harmonic process in D.13(i), for every consistent original tree. -/
theorem ObjectiveSampling.nearSingleton_convergence (sample : ObjectiveSampling D R X P β κ v₀)
    (moments : RewardMoments D R M₂) (T : ReducedTree D.ActiveClass) (full : FullMonotone T)
    (two : 2 ≤ Fintype.card D.ActiveClass) {z : ℝ}
    (hz : max (cutoff T (full.assumptions T two)) (2*magnitude T/shareMargin T) < z)
    (actual : D.reducedTree = shift T z) :
    ∃ v : Valuation D.ActiveClass, IsSVE D.reducedTree β v ∧ (∀ u, IsSVE D.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v,propensity D.reducedTree β v)) := by
  have base : shift D.reducedTree (-z) = T := by rw [actual]; simpa only [neg_neg] using undo T (-z)
  have h : Assumptions (shift D.reducedTree (-z)) := by rw [base]; exact full.assumptions T two
  exact sample.highSingleton_convergence moments z h (by simpa only [base] using (max_lt_iff.mp hz).1)

end CQL.Probability
