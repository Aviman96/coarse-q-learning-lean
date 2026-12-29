module

public import CQL.Dynamics.CompetitiveDivergence
public import CQL.Dynamics.CompetitiveNormalizedChain
public import CQL.Dynamics.OneClassChainSet
import Mathlib.Topology.Algebra.Module.Cardinality
import CQL.Equilibrium.Elementary

/-!
# Collapse of joint chain sets under a countable SVE fiber

The dense set for testing the potential contains only levels outside the
image of the *equilibrium* histories. Once the derivative is zero the
valuation is itself an equilibrium. The same contact principle applied to
each valuation coordinate gives a single joint point.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (hK : IsJointChainSet T β K) {p q : Valuation S × Valuation S} {b : S → ℝ}

theorem history_constant (hb : Benchmark T b) (hβ : 0 < (β : ℝ))
    (hc : (sveSet T β).Countable) (hp : p ∈ K) (hq : q ∈ K) :
    historyValue hK b p = historyValue hK b q := by
  refine hK.scalar_eq_of_contact (du := historyRate hK) (historyValue_cont hK b) ?_
    ((hc.image (normalizedValue T β b)).dense_compl ℝ) ?_ hp hq
  · intro z hz t ht
    rw [← hK.orbit_agrees hz ht]
    exact (history_derivative hK hb hβ z hz t).hasDerivWithinAt.congr
      (fun s hs => congrArg (historyValue hK b) (hK.orbit_agrees hz hs).symm)
      (congrArg (historyValue hK b) (hK.orbit_agrees hz ht).symm)
  intro c h
  right
  intro z hz he
  refine lt_of_le_of_ne (historyRate_nonneg hK hz) ?_
  intro hr
  apply h
  refine ⟨z.1,history_equilibrium hK hb hβ hz hr.symm,?_⟩
  rw [← he,historyValue,normalizedValue,history_eq_policy hK hβ hz hr.symm]

include hK in
theorem joint_equilibrium (hb : Benchmark T b) (hc : (sveSet T β).Countable)
    (hp : p ∈ K) : IsSVE T β p.1 := by
  rcases eq_or_lt_of_le β.coe_nonneg with he | hβ
  · have ez : β = 0 := Subtype.ext he.symm
    subst β
    funext i
    exact hK.valuation_eq_of_constant_assessment
      (fun z _ => congrFun ((assessment_zero_eq T z.1).trans
        (assessment_zero_eq T p.1).symm) i) hp
  exact history_equilibrium hK hb hβ hp ((history_derivative hK hb hβ).eq_zero hp
    (fun _ hz => (history_constant hK hb hβ hc hp hz).le))

include hK in
theorem joint_singleton (h : ConstantCompetitivePayoffs T) (hc : (sveSet T β).Countable) :
    ∃ v, IsSVE T β v ∧ K = {(v, propensity T β v)} := by
  obtain ⟨b,hb⟩ := (benchmark_iff T).mp h
  apply hK.eq_singleton_of_constant_valuation
  intro y hy z hz
  funext i
  refine hK.scalar_eq_of_contact (u := fun w => w.1 i)
    (du := fun w => propensity T β w.1 i / w.2 i * (assessment T β w.1 i - w.1 i))
    (by fun_prop)
    (fun w hw t ht => (jointTrajectory_deriv_coords
      (jointFlow_trajectory T β (hK.domain hw)).2 ht i).1)
    ((hc.image (fun v => v i)).dense_compl ℝ) ?_ hy hz
  intro c hbad
  exact Or.inl fun w hw he => (hbad ⟨w.1,joint_equilibrium hK hb hc hw,he⟩).elim

end CQL.Competitive
