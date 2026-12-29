module

public import CQL.Degree.Application
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-!
# The ambient index on every finite slice

The enlarged box contains every zero strictly, even when some
payoff intervals have collapsed. The sum of the intrinsic local
degrees is invariant under movement to sensitivity zero.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Set Filter Degree Direct
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def outerBox : Set (Valuation S) :=
  {v | ∀ i, v i ∈ Ioo (payoffMin T i - 1) (payoffMax T i + 1)}

theorem outerBox_open : IsOpen (outerBox T) := by
  change IsOpen {v : Valuation S | ∀ i, v i ∈ Ioo (payoffMin T i - 1) (payoffMax T i + 1)}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem payoff_subset : payoffBox T ⊆ outerBox T := by
  intro v hv i
  exact ⟨by linarith [hv.1 i],by linarith [hv.2 i]⟩

theorem clear_frontier (β : Sensitivity) {c : Valuation S} (hc : c ∈ payoffBox T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {v : Valuation S} (hv : v ∈ frontier (outerBox T)) :
    v - ((1-t) • c + t • assessment T β v) ≠ 0 := by
  intro h
  have hk : Convex ℝ (payoffBox T) := convex_Icc (payoffMin T) (payoffMax T)
  have he := hk hc (assessment_mem_payoffBox T β v) (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)
  rw [← sub_eq_zero.mp h] at he
  exact hv.2 ((outerBox_open T).interior_eq.symm ▸ payoff_subset T he)

theorem ambient_degree (β : Sensitivity) :
    indexSum T (fun _ => outerBox T) β = 1 := by
  have hall (b : Sensitivity) (p : Valuation S) (hp : IsSVE T b p) :
      p ∈ outerBox T :=
    payoff_subset T (show p ∈ payoffBox T from (show p = assessment T b p from hp).symm ▸ assessment_mem_payoffBox T b p)
  have hl : Label T (fun _ => outerBox T) := by
    intro b p hp
    exact .of_forall fun z hz => iff_of_true (hall _ _ hz) (hall _ _ hp)
  have he : (finite_all_fibers T 0).toFinset = {assessment T 0 0} := by
    ext x
    simp [sveSet_zero]
  rw [hl.invariant β 0,indexSum,he,Finset.sum_singleton,ite_eq_left
    (payoff_subset T (assessment_mem_payoffBox T 0 0)),index_zero]

theorem total_degree (β : Sensitivity) :
    ∑ p ∈ (finite_all_fibers T β).toFinset, equilibriumIndex T β p = 1 := by
  rw [← ambient_degree T β,indexSum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he : IsSVE T β p := (finite_all_fibers T β).mem_toFinset.mp hp
  exact (ite_eq_left (payoff_subset T (show p ∈ payoffBox T from (show p = assessment T β p from he).symm ▸ assessment_mem_payoffBox T β p))).symm

end CQL.FoldIndex
