module

public import CQL.FoldIndex.Total
import Mathlib.Tactic.Linarith

/-! # The whole printed homotopy stays uniformly away from the boundary -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open FoldIndex Metric

def bracket (T : ReducedTree S) (β : Sensitivity) (c : Valuation S) (t : ℝ)
    (v : Valuation S) := (1-t) • c + t • assessment T β v

def H (T : ReducedTree S) (β : Sensitivity) (c : Valuation S) (t : ℝ)
    (v : Valuation S) := v - bracket T β c t v

theorem endpoints (T : ReducedTree S) (β : Sensitivity) (c : Valuation S) :
    H T β c 0 = (fun v => v - c) ∧ H T β c 1 = Regularity.residual T β := by
  constructor <;> funext v <;> simp [H,bracket,Regularity.residual]

theorem bracket_mem (β : Sensitivity) (hc : c ∈ payoffBox T)
    (ht : t ∈ Icc (0:ℝ) 1) (v : Valuation S) :
    bracket T β c t v ∈ payoffBox T :=
  (convex_Icc (𝕜 := ℝ) (payoffMin T) (payoffMax T))
    hc (assessment_mem_payoffBox T β v) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem buffer {b : Valuation S} (hv : v ∈ payoffBox T) (hb : ‖b‖ < 1) :
    v + b ∈ outerBox T := by
  intro i
  have hh := abs_lt.mp (show |b i| < 1 from (norm_le_pi_norm b i).trans_lt hb)
  rw [Pi.add_apply]
  exact ⟨by linarith [hv.1 i, hh.1],by linarith [hv.2 i, hh.2]⟩

theorem target_inside (hc : c ∈ payoffBox T) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : ‖H T β c t v‖ < 1) : v ∈ outerBox T := by
  have hh := buffer (bracket_mem β hc ht v) hv
  simpa only [H, add_sub_cancel] using hh

theorem boundary (β : Sensitivity) (hc : c ∈ payoffBox T) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ frontier (outerBox T)) : 1 ≤ ‖H T β c t v‖ := by
  refine le_of_not_gt fun h => hv.2 ?_
  rw [(outerBox_open T).interior_eq]
  exact target_inside hc ht h

end CQL.ThreeArguments
