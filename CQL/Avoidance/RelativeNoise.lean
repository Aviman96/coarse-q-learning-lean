module

public import CQL.Avoidance.EulerWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Nonvanishing weight of the first calendar block
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter
open scoped Topology
variable {I : Type*} [Fintype I] [Nonempty I] (κ : Prior I) {n : ℕ} {z : ℂ}

def coefficient (κ : Prior I) (z : ℂ) (n k : ℕ) :=
  inverseEuler (mesh κ n) z (k+1) * (mesh κ n k : ℂ)

def fraction (z : ℂ) : ℝ := ((Real.exp ‖z‖)⁻¹ / 3)^2

theorem fraction_pos (z : ℂ) : 0 < fraction z := by unfold fraction; positivity

theorem coefficient_norm (z : ℂ) (n k : ℕ) :
    ‖coefficient κ z n k‖ = ‖inverseEuler (mesh κ n) z (k+1)‖ * mesh κ n k := by
  rw [coefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mesh_pos κ _ _).le]

theorem coefficient_upper (hz : 0 < z.re) (hn : 0 < n) (l : ℕ) :
    ∑ j ∈ Finset.range l, ‖coefficient κ z n j‖^2 ≤ scale n ^ 2 := by
  refine le_trans (Finset.sum_le_sum ?_) (mesh_sq_partial κ hn l)
  intro k _
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [coefficient_norm]
  exact mul_le_of_le_one_left (mesh_pos κ _ _).le
    ((inverse_le (half_pos hz) (half_lt_self hz) (mesh_pos κ n) (k+1)).trans
      (discount_le (half_pos hz) (mesh_pos κ n) _))

theorem coefficient_lower (hz : 0 < z.re) (hn : 0 < n) (hκ : priorMass κ ≤ n) :
    fraction z * scale n ^ 2 ≤ ∑ j ∈ Finset.range n, ‖coefficient κ z n j‖^2 := by
  let c := (Real.exp ‖z‖)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hi {k : ℕ} (hk : k < n) : c ≤ ‖inverseEuler (mesh κ n) z (k+1)‖ := by
    refine (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr ?_
    rw [mul_comm]
    have he := Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (norm_nonneg z) (mesh_sum κ hn (Nat.succ_le_of_lt hk)))
    exact (inverse_block hz (mesh_pos κ n) (k+1)).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hl (k : ℕ) (hk : k ∈ Finset.range n) :
      (c * (1/(3*(n:ℝ))))^2 ≤ ‖coefficient κ z n k‖^2 := by
    rw [coefficient_norm]
    have h := Finset.mem_range.mp hk
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hi h) (mesh_lower κ hn hκ h) (by positivity) (norm_nonneg _)) _
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hl)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,scale_sq,fraction]
  unfold c
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

end CQL.Avoidance
