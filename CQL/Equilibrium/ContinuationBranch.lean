module

public import CQL.Equilibrium.ContinuationEquation
public import CQL.Equilibrium.ClassShift
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Real-analytic continuation at one regular SVE

December B.1(i), lines 2758–2759 and 2876–2878, and Main Theorem 1(i),
lines 539–546. The derivative in the implicit function theorem is taken
only in valuations. Other equilibria at this level may be singular.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity
open Filter Set
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private theorem det_iff (A : Valuation S →L[ℝ] Valuation S) :
    LinearMap.det A.toLinearMap ≠ 0 ↔ A.IsInvertible := by
  rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  constructor
  · intro hi
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩
  · rintro ⟨e,rfl⟩
    exact e.injective

theorem regularAt_iff_drift (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    RegularAt T β v ↔ (fderiv ℝ (normalizedDrift T β) v).IsInvertible := by
  rw [RegularAt,← fderiv_normalizedDrift_eq_normalizedJacobian,det_iff]

/-- The pointwise version of the printed regularity criterion, with sign I − Dg. -/
theorem regularAt_iff_residual (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    RegularAt T β v ↔
      (ContinuousLinearMap.id ℝ _ - fderiv ℝ (assessment T β) v).IsInvertible := by
  simp only [RegularAt,← det_iff,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot]
  have h : LinearMap.ker (normalizedJacobian T β v) =
      LinearMap.ker (ContinuousLinearMap.id ℝ _ - fderiv ℝ (assessment T β) v).toLinearMap := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change fderiv ℝ (assessment T β) v z - z = 0 ↔ z - fderiv ℝ (assessment T β) v z = 0
    rw [sub_eq_zero,sub_eq_zero,eq_comm]
  rw [h]

namespace Continuation
variable {H : MenuSupport S}

/-- Nonsingularity persists jointly in the model and valuation arguments. -/
theorem eventually_regularAt {x : Point H} {v : Valuation S}
    (hr : RegularAt (tree x) x.2 v) :
    ∀ᶠ z : Point H × Valuation S in 𝓝 (x,v), RegularAt (tree z.1) z.1.2 z.2 := by
  simp_rw [regularAt_iff_drift] at hr ⊢
  exact (continuous_derivative.tendsto (x,v)).eventually hr.eventually_nhds

/-- An ambient analytic map describes exactly the admissible local graph. -/
theorem analytic_branch (x : Point H) {v : Valuation S}
    (hv : IsSVE (tree x) x.2 v) (hr : RegularAt (tree x) x.2 v) :
    ∃ b : Ambient H → Valuation S, b (coords x) = v ∧ AnalyticAt ℝ b (coords x) ∧
      ∀ᶠ z : Point H × Valuation S in 𝓝 (x,v),
        z.2 ∈ sveSet (tree z.1) z.1.2 ↔ b (coords z.1) = z.2 := by
  have ha : ContDiffAt ℝ ω drift (coords x,v) := (analytic_drift x v).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ drift (coords x,v) ∘L .inr ℝ (Ambient H) (Valuation S)).IsInvertible := by
    rw [partial_drift]
    exact (regularAt_iff_drift _ _ _).mp hr
  refine ⟨ha.implicitFunction hn hi,ha.implicitFunction_apply_self hn hi,
    (ha.contDiffAt_implicitFunction hn hi).analyticAt,?_⟩
  filter_upwards [(continuous_embed.tendsto (x,v)).eventually
    (ha.eventually_apply_eq_iff_implicitFunction hn hi)] with z hz
  change drift (coords z.1,z.2) = drift (coords x,v) ↔ _ at hz
  rw [drift_coords,drift_coords,(normalizedDrift_eq_zero_iff _ _ _).mpr hv,
    normalizedDrift_eq_zero_iff] at hz
  exact hz

end Continuation

open Continuation

/-- A real-analytic branch, with a fixed open valuation neighborhood of
uniqueness. At zero its equilibrium property holds on the relative half-line. -/
theorem analytic_continuation (T : ReducedTree S) (β : Sensitivity) {v : Valuation S}
    (hv : IsSVE T β v) (hr : RegularAt T β v) :
    ∃ b : ℝ → Valuation S, b (β : ℝ) = v ∧ AnalyticAt ℝ b (β : ℝ) ∧
      ∃ U : Set (Valuation S), IsOpen U ∧ v ∈ U ∧
        ∀ᶠ t : Sensitivity in 𝓝 β, AnalyticAt ℝ b (t : ℝ) ∧
          U ∩ sveSet T t = {b (t : ℝ)} ∧ RegularAt T t (b (t : ℝ)) := by
  let x : Point T.support := (T.parameters,β)
  obtain ⟨g,hg,ha,hgraph⟩ := analytic_branch x hv hr
  let b (t : ℝ) := g ((T.parameters.mass,T.parameters.payoff),t)
  have han : AnalyticAt ℝ b (β : ℝ) :=
    ha.comp (f := fun t : ℝ => ((T.parameters.mass,T.parameters.payoff),t))
      (analyticAt_const.prod analyticAt_id)
  have hc : ContinuousAt (fun t : Sensitivity => b (t : ℝ)) β :=
    han.continuousAt.comp NNReal.continuous_coe.continuousAt
  have hinc : Continuous (fun z : Sensitivity × Valuation S => ((T.parameters,z.1),z.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  obtain ⟨U,ho,hu,hl⟩ := local_graph (F := sveSet T) (v := v)
    (b := fun t => b (t : ℝ)) hg hc
    ((hinc.tendsto (β,v)).eventually hgraph)
  refine ⟨b,hg,han,U,ho,hu,?_⟩
  have ht : Tendsto (fun t : Sensitivity => ((T.parameters,t),b (t : ℝ)))
      (𝓝 β) (𝓝 (x,v)) := by
    rw [← hg]
    exact (continuousAt_const.prodMk continuousAt_id).prodMk hc
  filter_upwards [(NNReal.continuous_coe.tendsto β).eventually han.eventually_analyticAt,
    hl,ht.eventually (eventually_regularAt (x := x) hr)] with t ht hu hr'
  exact ⟨ht,hu,hr'⟩

end CQL.Regularity
