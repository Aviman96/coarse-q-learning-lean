module

public import CQL.CorankOne.Constants

/-! # A transverse path of incidence payoffs at fixed menu probabilities -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Filter FoldIndex
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
    {β : Sensitivity} {v : Valuation S}

theorem payoff_persistence (h : PayoffEssential T β v) (b : Valuation S) :
    Persists (family (Regularity.residual T β) (fun _ => b)) (v,0) := by
  let q := fun t : ℝ => T.parameters.payoff + Regularity.lift T.support (-(t • b))
  have hc : Continuous q := continuous_const.add
    ((Regularity.lift T.support).continuous_of_finiteDimensional.comp
      (continuous_id.smul continuous_const).neg)
  have he : q 0 = T.parameters.payoff := by simp [q]
  have ht := hc.tendsto 0
  rw [he] at ht
  intro U hu
  filter_upwards [ht.eventually (h U hu)] with t hx
  obtain ⟨x,hx,hx'⟩ := hx
  refine ⟨x,hx,?_⟩
  change x = assessment (Regularity.translate T (-(t • b))) β x at hx'
  rw [Regularity.translate_assessment,← sub_eq_add_neg] at hx'
  change x - assessment T β x + t • b = 0
  rw [sub_eq_add_neg,add_right_comm,← sub_eq_add_neg,sub_eq_zero]
  exact eq_sub_iff_add_eq.mp hx'

theorem payoff_unit (hv : IsSVE T β v) (hd : corank T β v ≤ 1) (h : PayoffEssential T β v) :
    Degree.equilibriumIndex T β v = 1 ∨ Degree.equilibriumIndex T β v = -1 :=
  criterion hv hd fun b hb => ⟨fun _ => b,contDiff_const,hb,payoff_persistence h b⟩

end CQL.CorankOne
