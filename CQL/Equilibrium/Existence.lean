module

public import CQL.Equilibrium.HighSensitivity
public import CQL.Dynamics.SmoothFields
public import FixedPoint.Brouwer.KKM

/-! Brouwer fixed points of the assessment map, including payoff boxes with
collapsed coordinates. Appendix A.2, B.1(i)–(ii) and main Theorem 1(i). -/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- At every finite sensitivity the payoff box contains a smooth valuation equilibrium. -/
theorem exists_isSVE_mem_payoffBox (β : Sensitivity) : ∃ v ∈ payoffBox T, IsSVE T β v := by
  have maps : MapsTo (assessment T β) (payoffBox T) (payoffBox T) :=
    fun v _ => assessment_mem_payoffBox T β v
  have convex : Convex ℝ (payoffBox T) := convex_Icc (payoffMin T) (payoffMax T)
  have nonempty : (payoffBox T).Nonempty := nonempty_Icc.mpr (payoffMin_le_max T)
  obtain ⟨v, hv, hfixed⟩ := Brouwer.KKM.exists_fixedPoint (s := payoffBox T) (f := assessment T β)
    convex (isCompact_payoffBox T) nonempty maps (contDiff_assessment T β).continuous.continuousOn
  exact ⟨v, hv, hfixed.symm⟩

/-- B.1(i) and main Theorem 1(i), including zero sensitivity. -/
theorem sveSet_nonempty_isCompact (β : Sensitivity) :
    (sveSet T β).Nonempty ∧ IsCompact (sveSet T β) := by
  obtain ⟨v, _, hfixed⟩ := exists_isSVE_mem_payoffBox T β
  exact ⟨⟨v, hfixed⟩, isCompact_sveSet T β⟩

/-- A.2 gives an equilibrium of both fields in their actual state domains. -/
theorem exists_joint_normalized_equilibrium (β : Sensitivity) :
    ∃ v ∈ payoffBox T, IsSVE T β v ∧ IsSVEPair T β v (logitProfile T.support β v) ∧
      normalizedDrift T β v = 0 ∧ (v, propensity T β v) ∈ jointStateDomain S ∧
      jointDrift T β (v, propensity T β v) = 0 := by
  obtain ⟨v, hv, hfixed⟩ := exists_isSVE_mem_payoffBox T β
  have hx := propensity_mem_positiveSimplex T β v
  exact ⟨v, hv, hfixed, (isSVEPair_iff T β v _).2 ⟨rfl, hfixed⟩,
    (normalizedDrift_eq_zero_iff T β v).2 hfixed, ⟨mem_univ _, hx⟩,
    (jointDrift_eq_zero_iff T β v ⟨_, hx⟩).2 ⟨hfixed, rfl⟩⟩

/-- B.1(ii) gives a nonempty compact limiting fiber and uniform proximity of every finite fiber. -/
theorem lsveSet_nonempty_isCompact_and_tendsto :
    (lsveSet T).Nonempty ∧ IsCompact (lsveSet T) ∧
      Tendsto (fun β : Sensitivity => sSup ((fun v : Valuation S => Metric.infDist v (lsveSet T)) ''
        sveSet T β)) atTop (𝓝 0) := by
  have finiteNonempty (β : Sensitivity) := (sveSet_nonempty_isCompact T β).1
  exact ⟨(lsveSet_nonempty_iff T).2 (fun β => ⟨β, le_rfl, finiteNonempty β⟩),
    isCompact_lsveSet T, tendsto_sSup_infDist_lsveSet T finiteNonempty⟩

end CQL
