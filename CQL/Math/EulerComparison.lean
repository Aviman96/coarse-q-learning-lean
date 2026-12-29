module

public import CQL.Math.TimeMesh
public import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A discrete Grönwall estimate for perturbed Euler paths. The noise enters
through differences of its cumulative signed sum, so neither its absolute
variation nor a bound on its individual unweighted observations is needed. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL.TimeMesh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (M : TimeMesh)

theorem sum_steps {n m : ℕ} (h : n ≤ m) : ∑ i ∈ Finset.Ico n m, M.step i = M.time m - M.time n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [Finset.sum_Ico_succ_top h, ih, step]
    ring

/-- Compare two grid paths on an arbitrary finite window. The Euler residual
of the comparison path is bounded by δ times each step. η bounds all
cumulative noise differences relative to the initial grid point. -/
theorem grid_comparison (F : E → E) (a b p : ℕ → E) {n m : ℕ} (hnm : n ≤ m)
    {L η δ : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (ha : ∀ j ∈ Finset.Ico n m, a (j+1)-a j = M.step j • F (a j) + (p (j+1)-p j))
    (hb : ∀ j ∈ Finset.Ico n m, ‖b (j+1) - b j - M.step j • F (b j)‖ ≤ M.step j * δ)
    (hlip : ∀ j ∈ Finset.Ico n m, ‖F (a j) - F (b j)‖ ≤ L * ‖a j-b j‖)
    (hp : ∀ j ∈ Finset.Icc n m, ‖p j-p n‖ ≤ η) :
    ‖a m-b m‖ ≤ ((‖a n-b n‖ + (L*η+δ)*(M.time m-M.time n)) *
      Real.exp (L*(M.time m-M.time n))) + η := by
  let e (j : ℕ) := a j - b j - (p j-p n)
  let r (j : ℕ) := b (j+1)-b j - M.step j • F (b j)
  have back {j : ℕ} (hj : j ∈ Finset.Icc n m) : ‖a j-b j‖ ≤ ‖e j‖+η := by
    calc
      _ = ‖e j+(p j-p n)‖ := by simp [e]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hp j hj))
  have ρ : 0 ≤ L*η+δ := add_nonneg (mul_nonneg hL hη) hδ
  let u (j : ℕ) := ‖e (min j m)‖
  have hrec (j : ℕ) (hnj : n ≤ j) : u (j+1) ≤ (1+L*M.step j)*u j + (L*η+δ)*M.step j := by
    by_cases hj : j < m
    · have hmem := Finset.mem_Ico.mpr ⟨hnj,hj⟩
      have stepEq : e (j+1) = e j + M.step j • (F (a j)-F (b j)) - r j := by
        have hx := sub_eq_iff_eq_add.mp (ha j hmem)
        dsimp [e,r]
        rw [hx, smul_sub]
        abel
      have hnorm : ‖M.step j • (F (a j)-F (b j))‖ ≤ M.step j*(L*(‖e j‖+η)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (M.step_pos j)]
        exact mul_le_mul_of_nonneg_left ((hlip j hmem).trans (mul_le_mul_of_nonneg_left
          (back (Finset.mem_Icc.mpr ⟨hnj,hj.le⟩)) hL)) (M.step_pos j).le
      dsimp only [u]
      rw [min_eq_left (Nat.succ_le_iff.mpr hj), min_eq_left hj.le, stepEq]
      calc
        _ ≤ (‖e j‖ + ‖M.step j • (F (a j)-F (b j))‖) + ‖r j‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖e j‖ + M.step j*(L*(‖e j‖+η))) + M.step j*δ :=
          add_le_add (add_le_add le_rfl hnorm) (hb j hmem)
        _ = _ := by ring
    · have hj' := le_of_not_gt hj
      simp only [u,min_eq_right hj',min_eq_right (hj'.trans (Nat.le_succ j))]
      nlinarith [mul_nonneg (mul_nonneg hL (M.step_pos j).le) (norm_nonneg (e m)),
        mul_nonneg ρ (M.step_pos j).le]
  have bound := discrete_gronwall (u := u) (c := fun j => L*M.step j) (b := fun j => (L*η+δ)*M.step j)
    (norm_nonneg _) hrec (fun j _ => mul_nonneg hL (M.step_pos j).le)
    (fun j _ => mul_nonneg ρ (M.step_pos j).le) hnm
  simp only [u, min_self, min_eq_left hnm, ← Finset.mul_sum, M.sum_steps hnm] at bound
  have init : e n = a n-b n := by simp [e]
  rw [init] at bound
  exact (back (Finset.mem_Icc.mpr ⟨hnm,le_rfl⟩)).trans (add_le_add bound le_rfl)

end CQL.TimeMesh
