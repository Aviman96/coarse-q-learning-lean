module

public import CQL.ExceptionalArcs.FunctionalPolynomial
public import CQL.ExceptionalArcs.Germs
public import CQL.ExceptionalArcs.Locus
public import CQL.Equilibrium.EquilibriumIndex
public import CQL.Equilibrium.ContinuationFiber

/-!
# Finite equilibria, exceptional levels and regular continuation

December 24, lines 2824–2882, physical pages 61–62. All statements are
for ordinary equilibria on an arbitrary fixed finite reduced tree. The
exceptional levels here are exactly the projection of (B.7).
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open Regularity Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem finite_equilibria :
    UpperHemicontinuous (sveSet T) ∧ ∀ β : Sensitivity,
      (sveSet T β).Nonempty ∧ (sveSet T β).Finite ∧
        sveSet T β ⊆ intrinsicInterior ℝ (payoffBox T) :=
  ⟨upperHemicontinuous_sveSet T,fun β => ⟨(sveSet_nonempty_isCompact T β).1,
    Direct.finite_all_fibers T β,sveSet_subset_intrinsicInterior T β⟩⟩

/-- The extra roots of the joint dynamics lie on the simplex tangent.
Multiplicities include every normalized root already equal to −1. -/
theorem exceptional_levels :
    (locus T).Finite ∧ (levels T).Finite ∧ levels T ⊆ Ioi 0 ∧
    ∀ β : Sensitivity, (β : ℝ) ∉ levels T → ∀ v, IsSVE T β v →
      HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
      HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v)) ∧
      complexCharacteristicRoots (jointTangentJacobian T β v) =
        complexCharacteristicRoots (normalizedJacobian T β v) +
          Multiset.replicate (Fintype.card S - 1) (-1) := by
  refine ⟨locus_finite T,levels_finite T,levels_positive T,?_⟩
  intro β hb v hv
  obtain ⟨hn,hj⟩ := hyperbolic_off_levels T hb hv
  exact ⟨hn,hj,jointTangentJacobian_complexRoots T β v⟩

/-- Local uniqueness at one regular root needs no regularity of other roots. -/
theorem regular_root {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE T β v) (hr : RegularAt T β v) :
    (ContinuousLinearMap.id ℝ _ - fderiv ℝ (assessment T β) v).IsInvertible ∧
    ∃ b : ℝ → Valuation S, b (β : ℝ) = v ∧ AnalyticAt ℝ b (β : ℝ) ∧
      ∃ U : Set (Valuation S), IsOpen U ∧ v ∈ U ∧
        ∀ᶠ t : Sensitivity in 𝓝 β, AnalyticAt ℝ b (t : ℝ) ∧
          U ∩ sveSet T t = {b (t : ℝ)} ∧ RegularAt T t (b (t : ℝ)) :=
  ⟨(regularAt_iff_residual T β v).mp hr,analytic_continuation T β hv hr⟩

/-- At a regular level the signed sum uses I − Dg. Disjoint neighborhoods
and a common range of sensitivities give all nearby roots without repetition.
The neighborhood filter is relative to the admissible half-line. -/
theorem regular_level (β : Sensitivity) (hr : Regular T β) :
    (sveSet T β).Finite ∧ Odd (sveSet T β).ncard ∧
    (∀ [Fintype ↥(sveSet T β)], ∑ v : ↥(sveSet T β), orientationSign T β v = 1) ∧
    ∃ (b : ↥(sveSet T β) → ℝ → Valuation S) (U : Valuation S → Set (Valuation S)),
      (∀ i, b i (β : ℝ) = i) ∧
      (∀ v, v ∈ U v ∧ IsOpen (U v)) ∧ (sveSet T β).PairwiseDisjoint U ∧
      ∀ᶠ t : Sensitivity in 𝓝 β, (∀ i, AnalyticAt ℝ (b i) (t : ℝ)) ∧
        (∀ i : ↥(sveSet T β), U i ∩ sveSet T t = {b i (t : ℝ)}) ∧
        Function.Injective (fun i => b i (t : ℝ)) ∧
        range (fun i => b i (t : ℝ)) = sveSet T t ∧
        Regular T t ∧ (sveSet T t).Finite ∧ (sveSet T t).ncard = (sveSet T β).ncard := by
  obtain ⟨hf,g,U,hg,hu,hd,h⟩ := parameter_continuation (T.parameters,β) hr
  let b (i : ↥(sveSet T β)) (t : ℝ) := g i ((T.parameters.mass,T.parameters.payoff),t)
  refine ⟨hf,odd_count T β hr,signed_sum T β hr,b,U,hg,hu,hd,?_⟩
  have hc : Continuous (fun t : Sensitivity => (T.parameters,t)) :=
    continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto β).eventually h] with t ht
  refine ⟨fun i => ?_,ht.2⟩
  exact (ht.1 i).comp (f := fun s : ℝ => ((T.parameters.mass,T.parameters.payoff),s))
    (analyticAt_const.prod analyticAt_id)

/-- One-sided exhaustion at zero. The continuation itself is real analytic
on an ambient neighborhood, even if the payoff box has collapsed axes. -/
theorem zero_branch :
    normalizedJacobian T 0 (assessment T 0 0) = -1 ∧
    ∃ b : ℝ → Valuation S, b 0 = assessment T 0 0 ∧ AnalyticAt ℝ b 0 ∧
      ∀ᶠ t : Sensitivity in 𝓝 0, AnalyticAt ℝ b (t : ℝ) ∧
        sveSet T t = {b (t : ℝ)} ∧ Regular T t := by
  have hv : IsSVE T 0 (assessment T 0 0) := (isSVE_zero_iff T _).mpr rfl
  obtain ⟨_,b,hb,ha,U,ho,hu,h⟩ := regular_root T hv (regular_zero T _ hv)
  have hc : sveSet T 0 ⊆ U := by rw [sveSet_zero]; exact singleton_subset_iff.mpr hu
  refine ⟨?_,b,hb,ha,?_⟩
  · simp [normalizedJacobian,fderiv_assessment_zeroSensitivity]
    rfl
  · have hcont : UpperHemicontinuousAt (sveSet T) 0 := upperHemicontinuous_sveSet T 0
    filter_upwards [h,hcont.forall_isOpen _ ho hc] with t ht hU
    have he := ht.2.1
    rw [inter_eq_right.mpr hU] at he
    refine ⟨ht.1,he,?_⟩
    intro w hw
    have e : w ∈ sveSet T t := hw
    rw [he,mem_singleton_iff] at e
    exact e.symm ▸ ht.2.2

end CQL.ExceptionalArcs
