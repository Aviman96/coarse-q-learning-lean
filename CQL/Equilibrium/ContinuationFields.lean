module

public import CQL.Equilibrium.ContinuationEquation
public import CQL.Dynamics.SmoothFields
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform field and derivative estimates under payoff perturbations

December C.3, p. 74, lines 3759–3763. The joint field is differentiated
on the ambient positive-frequency domain. The estimates therefore apply
also to variations tangent to the frequency simplex.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity.Continuation
open Filter Set
open scoped Topology ContDiff

/-- Uniform estimates on a compact set of states, with the parameter fixed
when taking the state derivative. -/
theorem compact_C1 {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E → E) (p : P)
    {K : Set E} (hk : IsCompact K)
    (h : ∀ q z, z ∈ K → ContDiffAt ℝ 1 f.uncurry (q,z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, ‖q - p‖ < δ → ∀ z ∈ K,
      ‖f q z - f p z‖ < ε ∧ ‖fderiv ℝ (f q) z - fderiv ℝ (f p) z‖ < ε := by
  let J (q : P) (z : E) := (f q z,fderiv ℝ (f q) z)
  have hc : ContinuousOn J.uncurry (univ ×ˢ K) := by
    have hc' : ContinuousOn (fun a : P × E =>
        (f.uncurry a, fderiv ℝ f.uncurry a ∘L .inr ℝ P E)) (univ ×ˢ K) := by
      intro a ha
      have hh := h a.1 a.2 ha.2
      exact (hh.continuousAt.prodMk
        ((hh.continuousAt_fderiv (by simp)).clm_comp continuousAt_const)).continuousWithinAt
    apply hc'.congr
    rintro ⟨q,z⟩ hz
    have hd := ((h q z hz.2).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right q z)
    exact Prod.ext rfl hd.fderiv
  obtain ⟨U,hU,hclose⟩ := hk.mem_uniformity_of_prod (f := J) hc (mem_univ p)
    (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hU
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ,hδ,?_⟩
  intro q hq z hz
  have hdist : dist (J q z) (J p z) < ε :=
    hclose q (hd (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hq))) z hz
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm] at hdist
  exact hdist

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S) (β : Sensitivity)

/-- Keep all menu masses unchanged while allowing each incidence to vary. -/
def payoffPoint (q : Incidence T.support → ℝ) : Point T.support :=
  ({T.parameters with payoff := q},β)

theorem continuous_payoffPoint : Continuous (payoffPoint T β) := by
  let m : PositiveSimplex (Menu T.support) :=
    ⟨T.parameters.mass,T.parameters.mass_pos,T.parameters.sum_mass⟩
  have hm : Continuous (fun q : Incidence T.support → ℝ => (m,q)) :=
    continuous_const.prodMk continuous_id
  exact ((parametersHomeomorphProd T.support).symm.continuous.comp hm).prodMk continuous_const

theorem analytic_payoffCoords (q) :
    AnalyticAt ℝ (fun p => coords (payoffPoint T β p)) q := by
  change AnalyticAt ℝ (fun p => ((T.parameters.mass,p),(β : ℝ))) q
  exact (analyticAt_const.prod analyticAt_id).prod analyticAt_const

private theorem normalized_analytic (z : (Incidence T.support → ℝ) × Valuation S) :
    AnalyticAt ℝ (fun a => normalizedDrift (tree (payoffPoint T β a.1)) β a.2) z := by
  let e (a : (Incidence T.support → ℝ) × Valuation S) := (coords (payoffPoint T β a.1),a.2)
  have he : AnalyticAt ℝ e z :=
    ((analytic_payoffCoords T β z.1).comp analyticAt_fst).prod analyticAt_snd
  have hh := (analytic_drift (payoffPoint T β z.1) z.2).comp (f := e) he
  simp only [Function.comp_def,e,drift_coords] at hh
  exact hh

theorem normalized_C1 {K : Set (Valuation S)} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < δ →
      let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
      ∀ v ∈ K, ‖normalizedDrift Q β v - normalizedDrift T β v‖ < ε ∧
        ‖fderiv ℝ (normalizedDrift Q β) v - fderiv ℝ (normalizedDrift T β) v‖ < ε :=
  compact_C1 (fun q => normalizedDrift (tree (payoffPoint T β q)) β)
    T.parameters.payoff hk (fun q v _ => (normalized_analytic T β (q,v)).contDiffAt) hε

private theorem joint_smooth (q : Incidence T.support → ℝ) (z : Valuation S × Valuation S)
    (hz : z.2 ∈ positiveFrequencyDomain S) :
    ContDiffAt ℝ 1 (fun a => jointDrift (tree (payoffPoint T β a.1)) β a.2) (q,z) := by
  have hp : ContDiff ℝ 1 (fun a : (Incidence T.support → ℝ) × Valuation S × Valuation S =>
      propensity T β a.2.1) :=
    ((contDiff_propensity T β).of_le (by simp)).comp (contDiff_fst.comp contDiff_snd)
  have hn : ContDiffAt ℝ 1
      (fun a => normalizedDrift (tree (payoffPoint T β a.1)) β a.2.1) (q,z) :=
    (normalized_analytic T β (q,z.1)).contDiffAt.comp (q,z)
      (f := fun a => (a.1,a.2.1)) (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))
  apply ContDiffAt.prodMk _ (hp.sub (contDiff_snd.comp contDiff_snd)).contDiffAt
  apply contDiffAt_pi.mpr
  intro s
  apply ContDiffAt.mul _ (contDiffAt_pi.mp hn s)
  apply (contDiff_pi.mp hp s).contDiffAt.div
  · fun_prop
  · exact (mem_positiveFrequencyDomain.mp hz s).ne'

theorem joint_C1 {K : Set (Valuation S × Valuation S)} (hk : IsCompact K)
    (hx : ∀ z ∈ K, z.2 ∈ positiveFrequencyDomain S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < δ →
      let Q : ReducedTree S := ⟨T.support,{T.parameters with payoff := q}⟩
      ∀ z ∈ K, ‖jointDrift Q β z - jointDrift T β z‖ < ε ∧
        ‖fderiv ℝ (jointDrift Q β) z - fderiv ℝ (jointDrift T β) z‖ < ε :=
  compact_C1 (fun q => jointDrift (tree (payoffPoint T β q)) β)
    T.parameters.payoff hk (fun q z hz => joint_smooth T β q z (hx z hz)) hε

end CQL.Regularity.Continuation
