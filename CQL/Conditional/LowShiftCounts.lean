module

public import CQL.Conditional.AllFibers
public import CQL.Dynamics.LowShiftCounts

/-!
# The two eventual low-shift counts under the explicit X04 input

The geometric input is used only to bound the exceptional sensitivities
for a fixed shifted tree. The signed count and the expansion test are
ordinary theorems.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open CQL.HighSingleton Set

universe u

variable {S : Type u} [Fintype S] [DecidableEq S]

theorem low_shift_counts (X04 : RealExpProjectionInput.{u})
    (T : ReducedTree S) (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    ∃ B : Sensitivity, ∀ β ≥ B,
      CountsAt (shift T z) (hittingFamily T).card β := by
  obtain ⟨B, hb⟩ := (low_shift_counts_outside T h hz).2
  obtain ⟨M, hm⟩ := (finite_exceptional (shift T z) X04).bddAbove
  let b : Sensitivity := ⟨max (M + 1) 0, le_max_right _ _⟩
  refine ⟨max B b, fun β hβ => hb β (le_of_max_le_left hβ) ?_⟩
  have he : M + 1 ≤ (β : ℝ) :=
    (le_max_left _ _).trans (show (b : ℝ) ≤ (β : ℝ) from le_of_max_le_right hβ)
  exact fun hp => (lt_add_of_pos_right M zero_lt_one).not_ge (he.trans (hm hp))

end CQL.Conditional
