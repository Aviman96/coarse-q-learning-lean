module

public import CQL.Equilibrium.Continuation
public import CQL.Equilibrium.HyperbolicDimensions
public import CQL.Dynamics.RelativeJointDynamics

/-!
# Dimensions under payoff perturbations

December C.3, pp. 73–74, lines 3702–3720 and 3817–3820. One neighborhood
of the full incidence array preserves the finite count and the two
dimensions at each corresponding equilibrium of each actual mean field.
Only the benchmark is required to have constant competitive-menu payoffs.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity
open Filter Set Continuation
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Comparison of the normalized and intrinsic joint characteristic roots.
The two state spaces are compared separately, each to its own benchmark. -/
def SameDimensions (Q : ReducedTree S) (γ : Sensitivity) (w : Valuation S)
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  let n := complexCharacteristicRoots (normalizedJacobian Q γ w)
  let n₀ := complexCharacteristicRoots (normalizedJacobian T β v)
  let j := complexCharacteristicRoots (jointTangentJacobian Q γ w)
  let j₀ := complexCharacteristicRoots (jointTangentJacobian T β v)
  stableRootCount n = stableRootCount n₀ ∧ unstableRootCount n = unstableRootCount n₀ ∧
  stableRootCount j = stableRootCount j₀ ∧ unstableRootCount j = unstableRootCount j₀

/-- At stationary points this is exactly the comparison using Fréchet derivatives
in valuations and in the two relative joint charts centered at the stationary pairs. -/
theorem sameDimensions_iff_derivatives {Q T : ReducedTree S} {γ β : Sensitivity}
    {w v : Valuation S} (hw : IsSVE Q γ w) (hv : IsSVE T β v) :
    SameDimensions Q γ w T β v ↔
      let n := complexCharacteristicRoots (fderiv ℝ (normalizedDrift Q γ) w).toLinearMap
      let n₀ := complexCharacteristicRoots (fderiv ℝ (normalizedDrift T β) v).toLinearMap
      let j := complexCharacteristicRoots
        (fderiv ℝ (relativeJointDrift Q γ (w,propensity Q γ w)) 0).toLinearMap
      let j₀ := complexCharacteristicRoots
        (fderiv ℝ (relativeJointDrift T β (v,propensity T β v)) 0).toLinearMap
      stableRootCount n = stableRootCount n₀ ∧ unstableRootCount n = unstableRootCount n₀ ∧
      stableRootCount j = stableRootCount j₀ ∧ unstableRootCount j = unstableRootCount j₀ := by
  simp only [SameDimensions, fderiv_normalizedDrift_eq_normalizedJacobian,
    fderiv_relativeJointDrift Q γ w hw, fderiv_relativeJointDrift T β v hv]

/-- The two Jacobians preserve their half-plane counts locally at a
hyperbolic point, even when mass and sensitivity can also change. -/
theorem Continuation.eventually_dimensions {H : MenuSupport S} {x : Point H} {v : Valuation S}
    (hh : BothHyperbolic (tree x) x.2 v) :
    ∀ᶠ z : Point H × Valuation S in 𝓝 (x,v), BothHyperbolic (tree z.1) z.1.2 z.2 ∧
      SameDimensions (tree z.1) z.1.2 z.2 (tree x) x.2 v := by
  have hn := hh.1
  rw [← fderiv_normalizedDrift_eq_normalizedJacobian] at hn
  have he := (continuous_derivative.tendsto (x,v)).eventually (operator_dimensions _ hn)
  simp_rw [fderiv_normalizedDrift_eq_normalizedJacobian] at he
  filter_upwards [he] with z hz
  obtain ⟨hb,hs,hu⟩ := hz
  obtain ⟨hj,hju⟩ :=
    jointTangentJacobian_hyperbolicity_and_unstable_count (tree z.1) z.1.2 z.2
  refine ⟨⟨hb,hj.mp hb⟩,hs,hu,?_,?_⟩
  · rw [jointTangentJacobian_stable_count, jointTangentJacobian_stable_count, hs]
  · rw [← hju, ← (jointTangentJacobian_hyperbolicity_and_unstable_count (tree x) x.2 v).2, hu]

private theorem joint_range {I : Type*} (T : ReducedTree S) (β : Sensitivity)
    (f : I → Valuation S) (h : range f = sveSet T β) :
    range (fun i => (f i,propensity T β (f i))) =
      {z | z ∈ jointStateDomain S ∧ jointDrift T β z = 0} := by
  rw [range_comp' (fun v => (v,propensity T β v)) f, h]
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hp := propensity_mem_positiveSimplex T β v
    exact ⟨⟨mem_univ _,hp⟩,(jointDrift_eq_zero_iff T β v ⟨_,hp⟩).mpr ⟨hv,rfl⟩⟩
  · rintro ⟨hz,hzero⟩
    obtain ⟨hv,hx⟩ := (jointDrift_eq_zero_iff T β z.1 ⟨_,hz.2⟩).mp hzero
    exact ⟨z.1,hv,Prod.ext rfl hx.symm⟩

/-- C.3, the equilibrium count and the two dimensions. There is one radius
for every incidence array, both fields and every equilibrium. The same
analytic valuation labels and their continuous lifts exhaust both sets of
stationary points. No restriction is imposed on the perturbed table q. -/
theorem payoff_dimensions (T : ReducedTree S) (β : Sensitivity)
    (hc : ConstantCompetitivePayoffs T) (hr : PrintedRegular T β) :
    FiniteHyperbolic T β ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ (b : ↥(sveSet T β) → (Incidence T.support → ℝ) → Valuation S)
        (U : Valuation S → Set (Valuation S)),
        (∀ i, b i T.parameters.payoff = i) ∧
        (∀ v, v ∈ U v ∧ IsOpen (U v)) ∧ (sveSet T β).PairwiseDisjoint U ∧
        (∀ i, AnalyticOnNhd ℝ (b i) {q | ‖q - T.parameters.payoff‖ < ε}) ∧
        (∀ i, ContinuousOn (fun q => (b i q,propensity T β (b i q)))
          {q | ‖q - T.parameters.payoff‖ < ε}) ∧
        ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < ε →
          let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
          (∀ i : ↥(sveSet T β), U i ∩ sveSet Q β = {b i q}) ∧
          Function.Injective (fun i => b i q) ∧ range (fun i => b i q) = sveSet Q β ∧
          range (fun i => (b i q,propensity Q β (b i q))) =
            {z | z ∈ jointStateDomain S ∧ jointDrift Q β z = 0} ∧
          PrintedRegular Q β ∧ FiniteHyperbolic Q β ∧ (sveSet Q β).ncard = (sveSet T β).ncard ∧
          ∀ i, SameDimensions Q β (b i q) T β i := by
  obtain ⟨hf,ε,hε,b,U,hb,ho,hd,hcont,han,h⟩ := payoff_continuation T β hr
  have hh := finite_hyperbolic T β hc ((printed_iff _ _).mp hr)
  let _ : Finite ↥(sveSet T β) := hf
  have near (i : ↥(sveSet T β)) : ∀ᶠ q in 𝓝 T.parameters.payoff,
      let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
      BothHyperbolic Q β (b i q) ∧ SameDimensions Q β (b i q) T β i := by
    have hl : Tendsto (b i) (𝓝 T.parameters.payoff) (𝓝 (i : Valuation S)) := by
      rw [← hb i]
      exact (han i _ (by simp [hε])).continuousAt
    have ht := ((continuous_payoffPoint T β).tendsto T.parameters.payoff).prodMk_nhds hl
    exact ht.eventually (eventually_dimensions (x := (T.parameters,β)) (hh.2 i i.property))
  obtain ⟨δ,hδ,hdim⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr near)
  have sub : {q | ‖q - T.parameters.payoff‖ < min ε δ} ⊆
      {q | ‖q - T.parameters.payoff‖ < ε} := by
    intro q hq
    simp only [mem_ofPred_eq, lt_min_iff] at hq ⊢
    exact hq.1
  refine ⟨hh,min ε δ,lt_min hε hδ,b,U,hb,ho,hd,fun i q hq => han i q (sub hq),?_,?_⟩
  · intro i
    exact ((hcont i).prodMk
      ((contDiff_propensity T β).continuous.comp_continuousOn (hcont i))).mono sub
  intro q hq
  let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
  obtain ⟨hl,hi,he,hr',hf',hn⟩ := h q (sub hq)
  have hball : q ∈ Metric.ball T.parameters.payoff δ :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (lt_min_iff.mp hq).2)
  have ds := hdim hball
  refine ⟨hl,hi,he,joint_range Q β _ he,hr',⟨hf',?_⟩,hn,fun i => (ds i).2⟩
  intro w hw
  obtain ⟨i,rfl⟩ := (show w ∈ range (fun i => b i q) by rw [he]; exact hw)
  exact (ds i).1

end CQL.Regularity
