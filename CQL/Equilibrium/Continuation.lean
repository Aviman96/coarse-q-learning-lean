module

public import CQL.Equilibrium.ContinuationFiber
public import CQL.Equilibrium.ContinuationFields
public import CQL.Equilibrium.PrintedRegularity

/-!
# Robustness of the number of SVE

December C.3, pp. 73–74, lines 3702–3720 and 3817–3819. The count and
implicit-function conclusions require only the printed regularity test at
the center. The argument allows arbitrary real incidence arrays within
one sup norm radius, holding support, menu law and sensitivity fixed.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity
open Filter Set Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The three separate perturbation families in B.1(iii), lines 2788–2790.
This is the implication from regularity alone. -/
theorem regular_essential_separate (T : ReducedTree S) (β : Sensitivity) {v : Valuation S}
    (hv : IsSVE T β v) (hr : RegularAt T β v) {U : Set (Valuation S)} (hu : U ∈ 𝓝 v) :
    let m : PositiveSimplex (Menu T.support) :=
      ⟨T.parameters.mass,T.parameters.mass_pos,T.parameters.sum_mass⟩
    (∀ᶠ t in 𝓝 β, ∃ w ∈ U, IsSVE T t w) ∧
    (∀ᶠ q in 𝓝 T.parameters.payoff, ∃ w ∈ U,
      IsSVE ⟨T.support,{T.parameters with payoff := q}⟩ β w) ∧
    (∀ᶠ p in 𝓝 m, ∃ w ∈ U,
      IsSVE ⟨T.support,⟨p.val,p.property.1,p.property.2,T.parameters.payoff⟩⟩ β w) := by
  intro m
  have he : ∀ᶠ x in 𝓝 (T.parameters,β), ∃ w ∈ U, IsSVE (tree x) x.2 w :=
    (regular_essential (T.parameters,β) hv hr hu).mono fun _ ⟨w,hw,hs,_⟩ => ⟨w,hw,hs⟩
  have ht : Continuous (fun t : Sensitivity => (T.parameters,t)) :=
    continuous_const.prodMk continuous_id
  have hp : Continuous (fun p : PositiveSimplex (Menu T.support) =>
      ((parametersHomeomorphProd T.support).symm (p,T.parameters.payoff),β)) :=
    ((parametersHomeomorphProd T.support).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).prodMk continuous_const
  exact ⟨(ht.tendsto β).eventually he,
    ((continuous_payoffPoint T β).tendsto T.parameters.payoff).eventually he,
    (hp.tendsto m).eventually he⟩

/-- At fixed mass and sensitivity, all SVE have unique continuous continuations
on the same ball, one for each original valuation. The branches are even analytic.
Regularity and the finite count persist throughout that ball. -/
theorem payoff_continuation (T : ReducedTree S) (β : Sensitivity) (hr : PrintedRegular T β) :
    (sveSet T β).Finite ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ (b : ↥(sveSet T β) → (Incidence T.support → ℝ) → Valuation S)
        (U : Valuation S → Set (Valuation S)),
        (∀ i, b i T.parameters.payoff = i) ∧
        (∀ v, v ∈ U v ∧ IsOpen (U v)) ∧ (sveSet T β).PairwiseDisjoint U ∧
        (∀ i, ContinuousOn (b i) {q | ‖q - T.parameters.payoff‖ < ε}) ∧
        (∀ i, AnalyticOnNhd ℝ (b i) {q | ‖q - T.parameters.payoff‖ < ε}) ∧
        ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < ε →
          let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
          (∀ i : ↥(sveSet T β), U i ∩ sveSet Q β = {b i q}) ∧
          Function.Injective (fun i => b i q) ∧ range (fun i => b i q) = sveSet Q β ∧
            PrintedRegular Q β ∧ (sveSet Q β).Finite ∧ (sveSet Q β).ncard = (sveSet T β).ncard := by
  obtain ⟨hf,g,U,hg,hu,hd,h⟩ := parameter_continuation (T.parameters,β) ((printed_iff _ _).mp hr)
  let w := payoffPoint T β
  have hc := continuous_payoffPoint T β
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto T.parameters.payoff).eventually h)
  let b (i : ↥(sveSet T β)) (q) := g i (coords (w q))
  have hm (q) (hq : ‖q - T.parameters.payoff‖ < ε) : q ∈ Metric.ball T.parameters.payoff ε :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hq)
  have han (i) : AnalyticOnNhd ℝ (b i) {q | ‖q - T.parameters.payoff‖ < ε} :=
    fun q hq => ((hball (hm q hq)).1 i).comp (f := fun p => coords (w p)) (analytic_payoffCoords T β q)
  refine ⟨hf,ε,hε,b,U,hg,hu,hd,fun i => (han i).continuousOn,han,?_⟩
  intro q hq
  obtain ⟨_,hl,hi,he,hr',hf',hn⟩ := hball (hm q hq)
  exact ⟨hl,hi,he,(printed_iff _ _).mpr hr',hf',hn⟩

/-- The equilibrium-count clause of C.3, with no restriction even on the
benchmark's competitive means. The perturbation includes every incidence. -/
theorem payoff_equilibrium_count (T : ReducedTree S) (β : Sensitivity) (hr : PrintedRegular T β) :
    (sveSet T β).Finite ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < ε →
        let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
        PrintedRegular Q β ∧ (sveSet Q β).Finite ∧ (sveSet Q β).ncard = (sveSet T β).ncard := by
  obtain ⟨hf,ε,hε,_,_,_,_,_,_,_,h⟩ := payoff_continuation T β hr
  exact ⟨hf,ε,hε,fun q hq => (h q hq).2.2.2⟩

/-- The same valuation labels give all stationary points of both actual
fields. Their frequency lift is continuous on the same payoff ball. -/
theorem stationary_continuation (T : ReducedTree S) (β : Sensitivity) (hr : PrintedRegular T β) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ b : ↥(sveSet T β) → (Incidence T.support → ℝ) → Valuation S,
        (∀ i, b i T.parameters.payoff = i) ∧
        (∀ i, ContinuousOn (fun q => (b i q,propensity T β (b i q)))
          {q | ‖q - T.parameters.payoff‖ < ε}) ∧
        ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < ε →
          let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
          Function.Injective (fun i => b i q) ∧
          range (fun i => b i q) = {v | normalizedDrift Q β v = 0} ∧
          range (fun i => (b i q,propensity T β (b i q))) =
            {z | z ∈ jointStateDomain S ∧ jointDrift Q β z = 0} := by
  obtain ⟨_,ε,hε,b,_,hb,_,_,hc,_,h⟩ := payoff_continuation T β hr
  refine ⟨ε,hε,b,hb,fun i => (hc i).prodMk
    ((contDiff_propensity T β).continuous.comp_continuousOn (hc i)),?_⟩
  intro q hq
  let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
  obtain ⟨_,hi,he,_⟩ := h q hq
  refine ⟨hi,?_,?_⟩
  · simp_rw [normalizedDrift_eq_zero_iff]
    exact he
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      have hv : b i q ∈ sveSet Q β := by rw [← he]; exact mem_range_self i
      have hp := propensity_mem_positiveSimplex T β (b i q)
      exact ⟨⟨mem_univ _,hp⟩,(jointDrift_eq_zero_iff Q β _ ⟨_,hp⟩).mpr ⟨hv,rfl⟩⟩
    · rintro ⟨hz,hzero⟩
      obtain ⟨hv,hx⟩ := (jointDrift_eq_zero_iff Q β z.1 ⟨z.2,hz.2⟩).mp hzero
      obtain ⟨i,hi⟩ := (show z.1 ∈ range (fun i => b i q) from he.symm ▸ hv)
      exact ⟨i,Prod.ext hi ((congrArg (propensity T β) hi).trans hx.symm)⟩

end CQL.Regularity
