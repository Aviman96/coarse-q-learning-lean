module

public import CQL.Math.TimeMesh
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# The two clocks in (A.13)

December 24, Proposition A.9. The maximal update before the floor
becomes inactive still has square-summable size and is little-o of
the faster gain.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Filter
open scoped Topology

def slow (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹
def fast (k : ℕ) : ℝ := ((k : ℝ) + 2) ^ (-(2/3) : ℝ)
def cutoff (k : ℕ) : ℝ := ((k : ℝ) + 2) ^ (-(1/6) : ℝ)
def scale (k : ℕ) : ℝ := slow k / cutoff k

theorem slow_pos (k : ℕ) : 0 < slow k := by unfold slow; positivity
theorem fast_pos (k : ℕ) : 0 < fast k := by unfold fast; positivity
theorem cutoff_pos (k : ℕ) : 0 < cutoff k := by unfold cutoff; positivity
theorem scale_pos (k : ℕ) : 0 < scale k := div_pos (slow_pos k) (cutoff_pos k)

private theorem base_one (k : ℕ) : 1 < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]

theorem fast_lt (k : ℕ) : fast k < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (base_one k) (by norm_num)

private theorem asPower (k : ℕ) : slow k = ((k : ℝ) + 2) ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_one]; rfl

theorem scale_eq (k : ℕ) : scale k = ((k : ℝ) + 2) ^ (-(5/6) : ℝ) := by
  rw [scale, asPower, cutoff, ← Real.rpow_sub (by positivity)]
  norm_num

theorem scale_lt (k : ℕ) : scale k < 1 := by
  rw [scale_eq]
  exact Real.rpow_lt_one_of_one_lt_of_neg (base_one k) (by norm_num)

private theorem power_sum (a : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ a) ↔ a < -1 := by
  have h := (summable_nat_add_iff 2 (f := fun k : ℕ => (k : ℝ) ^ a)).trans
    Real.summable_nat_rpow
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

theorem slow_unbounded : Tendsto (fun n => ∑ k ∈ Finset.range n, slow k) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (slow_pos k).le).mp
  simp_rw [funext asPower, power_sum]
  exact lt_irrefl _

theorem fast_unbounded : Tendsto (fun n => ∑ k ∈ Finset.range n, fast k) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (fast_pos k).le).mp
  exact fun h => (by norm_num : ¬(-(2/3) : ℝ) < -1) ((power_sum _).mp h)

theorem fast_square : Summable (fun k => fast k ^ 2) := by
  have h := (power_sum (-(2/3) * ((2 : ℕ) : ℝ))).mpr (by norm_num)
  exact h.congr fun k => Real.rpow_mul_natCast (by positivity) _ _

theorem scale_square : Summable (fun k => scale k ^ 2) := by
  have h := (power_sum (-(5/6) * ((2 : ℕ) : ℝ))).mpr (by norm_num)
  exact h.congr fun k => by rw [scale_eq, Real.rpow_mul_natCast (by positivity)]

private theorem vanish {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

theorem cutoff_zero : Tendsto cutoff atTop (𝓝 0) := vanish (by norm_num : 0 < (1/6 : ℝ))

theorem slow_zero : Tendsto slow atTop (𝓝 0) := by
  rw [funext asPower]
  exact vanish one_pos

theorem scale_fast : Tendsto (fun k => scale k / fast k) atTop (𝓝 0) := by
  refine cutoff_zero.congr fun k => ?_
  rw [scale_eq, fast, ← Real.rpow_sub (by positivity), cutoff]
  norm_num

theorem slow_fast : Tendsto (fun k => slow k / fast k) atTop (𝓝 0) := by
  refine (vanish (by norm_num : (0 : ℝ) < 1/3)).congr fun k => ?_
  rw [asPower, fast, ← Real.rpow_sub (by positivity)]
  norm_num

def mesh : TimeMesh where
  time n := ∑ k ∈ Finset.range n, slow k
  initial := by simp
  strict := strictMono_nat_of_lt_succ fun k => by simp [Finset.sum_range_succ, slow_pos]
  unbounded := slow_unbounded

theorem mesh_step (k : ℕ) : mesh.step k = slow k := by
  simp [TimeMesh.step, mesh, Finset.sum_range_succ]

end CQL.Probability.IPW
