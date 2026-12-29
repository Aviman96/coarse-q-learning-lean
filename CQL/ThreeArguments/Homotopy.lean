module

public import CQL.ThreeArguments.Box
import Mathlib.Analysis.Convex.Basic

/-!
# Degree along the printed path

Each sufficiently small regular target gives the same signed count,
including at times when zero itself may be a critical value. The
existence of arbitrarily small regular targets is part of the proof.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open FoldIndex Degree CQL.Orientation

theorem path_continuous (T : ReducedTree S) (β : Sensitivity) (c : Valuation S) :
    Continuous (fun z : ℝ × Valuation S => H T β c z.1 z.2) := by
  have ha := (contDiff_assessment T β).continuous
  unfold H bracket
  fun_prop

theorem path_admissible (β : Sensitivity) (hc : c ∈ payoffBox T)
    (ht : t ∈ Icc (0:ℝ) 1) : Admissible (H T β c t) := by
  constructor
  · have ha := contDiff_assessment T β
    unfold H bracket
    fun_prop
  · obtain ⟨B,hB⟩ := (isCompact_payoffBox T).exists_bound_of_continuousOn
      (continuous_id.continuousOn (s := payoffBox T))
    refine ⟨B,fun x => ?_⟩
    rw [H, sub_sub_cancel]
    exact hB _ (bracket_mem β hc ht x)

theorem shift_tally (hc : c ∈ payoffBox T) (ht : t ∈ Icc (0:ℝ) 1)
    {b : Valuation S} (hb : ‖b‖ < 1) (hg : Good (shifted (H T β c t) b)) :
    tally (shifted (H T β c t) b) (outerBox T) = 1 := by
  have he : marker (shifted (H T β c t) b) (outerBox T) =
      marker (shifted (H T β c t) b) univ := by
    funext x
    by_cases hz : x ∈ zeros (shifted (H T β c t) b)
    · have hxb : H T β c t x = b := sub_eq_zero.mp hz
      have hx := target_inside (β := β) (v := x) hc ht (by rwa [hxb])
      simp [marker,hz,hx]
    · simp [marker,hz]
  unfold tally
  rw [he]
  exact hg.total

/-- Characterization of the degree at zero by signed counts at nearby regular values. -/
def DegreeOne (U : Set (Valuation S)) (F : Valuation S → Valuation S) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ b, ‖b‖ < ε ∧ Good (shifted F b)) ∧
  (∀ b, ‖b‖ < 1 → Good (shifted F b) → tally (shifted F b) U = 1)

theorem degree_on_path (β : Sensitivity) (hc : c ∈ payoffBox T) (ht : t ∈ Icc (0:ℝ) 1) :
    DegreeOne (outerBox T) (H T β c t) :=
  ⟨fun _ h => (path_admissible β hc ht).regular h, fun _ h => shift_tally hc ht h⟩

end CQL.ThreeArguments
