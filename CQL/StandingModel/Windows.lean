module

public import CQL.Probability.HarmonicInterpolation
import Mathlib.Tactic.Linarith

/-! # More observations in every fixed positive span of late learning time -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

variable {S : Type*} [Fintype S] [Nonempty S] (κ : Prior S)

theorem duration (k : ℕ) :
    Tendsto (fun n => learningClock κ (n+k) - learningClock κ n) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (harmonicMesh_step_tendsto κ).comp (tendsto_add_atTop_nat k)
    rw [← zero_add (0:ℝ)]
    refine (h.add ih).congr ?_
    intro n
    change learningClock κ (n+k+1) - learningClock κ (n+k) +
      (learningClock κ (n+k) - learningClock κ n) = _
    exact sub_add_sub_cancel _ _ _

theorem observations {T : ℝ} (ht : 0 < T) :
    let M := harmonicMesh κ
    Tendsto (fun t => M.index (t+T) - M.index t) atTop atTop := by
  intro M
  refine tendsto_atTop.2 fun k => ?_
  have hd := ((duration κ k).comp M.tendsto_index).eventually (gt_mem_nhds ht)
  filter_upwards [hd,eventually_ge_atTop (0:ℝ)] with t h ht'
  have hl := (M.index_bounds ht').1
  have hu := (M.index_bounds (add_nonneg ht' ht.le)).2
  change M.time (M.index t + k) - M.time (M.index t) < T at h
  have he : M.index t + k < M.index (t+T) + 1 := M.strict.lt_iff_lt.mp (by linarith)
  omega

end CQL.StandingModel
