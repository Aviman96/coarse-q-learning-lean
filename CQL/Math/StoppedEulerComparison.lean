module

public import CQL.Math.EulerComparison
public import CQL.Math.EulerTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopped comparison on a finite mesh window

December 24, Proposition A.10, physical p. 58, lines 2517–2552.
The field is evaluated only up to the date preceding the endpoint. Thus
the estimate can be used to exclude a first exit without a bound on the
endpoint itself or an a priori assumption on the rest of the sample path.
-/

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace CQL.TimeMesh

variable (M : TimeMesh)

/-- On a mesh with steps bounded by one after date n, each m at least b
units of clock time later has a strictly earlier date k in that tail from
which the elapsed time lies in [b,b+1]. -/
theorem exists_preceding_window {n m : ℕ} {b : ℝ} (hb : 0 < b)
    (hstep : ∀ j ≥ n, M.step j ≤ 1) (hm : b ≤ M.time m - M.time n) :
    ∃ k, n ≤ k ∧ k < m ∧ M.time m - M.time k ∈ Icc b (b+1) := by
  let k := M.index (M.time m - b)
  have ht : M.time n ≤ M.time m - b := by linarith
  have hk : n ≤ k := by
    have h := M.index_mono (M.time_nonneg n) ht
    rwa [M.index_time] at h
  have hi : M.time k ≤ M.time m - b ∧ M.time m - b < M.time (k+1) :=
    M.index_bounds ((M.time_nonneg n).trans ht)
  have huv : M.time (k+1) - M.time k ≤ 1 := hstep k hk
  exact ⟨k,hk,M.strict.lt_iff_lt.mp (by linarith [hi.1]),
    by linarith [hi.1], by linarith [hi.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete Grönwall comparison with an exact ODE solution from the same
state. η bounds the signed cumulative perturbation on the window, while δ
bounds the individual time steps. The terminal state a m need not lie in K. -/
theorem stopped_euler_error (F : E → E) {K : Set E} {L : ℝ≥0} (hL : LipschitzOnWith L F K)
    {B : ℝ} (hB : 0 ≤ B) (hfield : ∀ y ∈ K, ‖F y‖ ≤ B)
    {b η δ : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (a p : ℕ → E) (Y : ℝ → E) {n m : ℕ} (hnm : n ≤ m)
    (ht : M.time m - M.time n ≤ b) (hzero : Y 0 = a n)
    (hY : ∀ u ∈ Icc 0 b, Y u ∈ K ∧ HasDerivWithinAt Y (F (Y u)) (Icc 0 b) u)
    (hK : ∀ j ∈ Finset.Ico n m, a j ∈ K)
    (ha : ∀ j ∈ Finset.Ico n m, a (j+1) - a j = M.step j • F (a j) + (p (j+1) - p j))
    (hstep : ∀ j ∈ Finset.Ico n m, M.step j ≤ δ)
    (hp : ∀ j ∈ Finset.Icc n m, ‖p j - p n‖ ≤ η) :
    dist (a m) (Y (M.time m - M.time n)) ≤
      ((L:ℝ)*η + L*B*δ) * b * Real.exp (L*b) + η := by
  let t (j : ℕ) := M.time j - M.time n
  let y (j : ℕ) := Y (t j)
  have hmem {j : ℕ} (hj : n ≤ j) (hj' : j ≤ m) : t j ∈ Icc 0 b :=
    ⟨sub_nonneg.mpr (M.strict.monotone hj), (sub_le_sub_right (M.strict.monotone hj') _).trans ht⟩
  have lip {u v : E} (hu : u ∈ K) (hv : v ∈ K) : ‖F u - F v‖ ≤ L*‖u - v‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul _ hu _ hv
  have trunc (j : ℕ) (hj : j ∈ Finset.Ico n m) :
      ‖y (j+1) - y j - M.step j • F (y j)‖ ≤ M.step j * ((L:ℝ)*B*δ) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    have htime : t (j+1) - t j = M.step j := by dsimp [t,step]; ring
    have hode := ode_euler_error (fun u hu => (hY u hu).2)
      (fun u hu => hfield _ (hY u hu).1) L.property hB
      (fun s hs u hu => lip (hY u hu).1 (hY s hs).1)
      (hmem hl hu.le).1 (sub_nonneg.mp (htime ▸ (M.step_pos j).le))
      (hmem (hl.trans (Nat.le_succ j)) (Nat.succ_le_iff.mpr hu)).2
    rw [htime] at hode
    exact hode.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstep j hj)
      (mul_nonneg L.property hB)) (M.step_pos j).le)
  have cmp := M.grid_comparison F a y p hnm L.property hη (show 0 ≤ (L:ℝ)*B*δ by positivity)
    ha trunc (fun j hj => lip (hK j hj)
      (hY _ (hmem (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le)).1) hp
  have init : y n = a n := by simpa [y,t] using hzero
  rw [init, sub_self, norm_zero, zero_add] at cmp
  rw [dist_eq_norm]
  have hr : 0 ≤ (L:ℝ)*η + L*B*δ := by positivity
  exact cmp.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht hr)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht L.property))
    (Real.exp_pos _).le (mul_nonneg hr hb)) le_rfl)

end CQL.TimeMesh
