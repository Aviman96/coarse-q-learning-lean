module

public import CQL.FoldIndex.Joint

/-!
# Empty sensitivity side and vanishing local index

At zero sensitivity there is no singular solution. Hence the
sensitivity test at a singular solution uses both admissible sides.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem sensitivity_removes (h : MorseGraph T) (hv : IsSVE T β v)
    (hn : ¬ RegularAt T β v) : ¬ SensitivityEssential T β v := by
  intro hc
  apply no_persistence h hv hn (analytic_equation T _) (fun _ => rfl) (fun _ => rfl)
  have ht : Tendsto Real.toNNReal (𝓝 (β:ℝ)) (𝓝 β) := by
    simpa using continuous_real_toNNReal.tendsto (β:ℝ)
  intro U hu
  filter_upwards [ht.eventually (hc U hu),eventually_gt_nhds (singular_pos hv hn)] with t hs hp
  obtain ⟨w,hw,h'⟩ := hs
  have he := (equation_iff T t.toNNReal w).mpr h'
  rw [Real.coe_toNNReal t hp.le] at he
  exact ⟨w,hw,he⟩

theorem fold_index (h : MorseGraph T) (hv : IsSVE T β v)
    (hn : ¬ RegularAt T β v) : Degree.equilibriumIndex T β v = 0 := by
  by_contra he
  exact sensitivity_removes h hv hn (essential_of_index he).sensitivity

theorem index_iff (h : MorseGraph T) (hv : IsSVE T β v) :
    Degree.equilibriumIndex T β v ≠ 0 ↔ RegularAt T β v :=
  ⟨fun he => Classical.byContradiction fun hn => he (fold_index h hv hn),index_of_regular hv⟩

theorem joint_iff (h : MorseGraph T) (hv : IsSVE T β v) :
    JointEssential T β v ↔ RegularAt T β v :=
  ⟨fun hj => Classical.byContradiction fun hn => sensitivity_removes h hv hn hj.sensitivity,
    fun hr => essential_of_index (index_of_regular hv hr)⟩

theorem sensitivity_iff (h : MorseGraph T) (hv : IsSVE T β v) :
    SensitivityEssential T β v ↔ RegularAt T β v :=
  ⟨fun hs => Classical.byContradiction fun hn => sensitivity_removes h hv hn hs,
    fun hr => ((joint_iff h hv).mpr hr).sensitivity⟩

end CQL.FoldIndex
