module

public import CQL.Avoidance.Damping
import Mathlib.Tactic.Linarith

/-!
# Subtract accumulated noise before discounting

Only the partial sums of the noise enter the deterministic bound.
The step errors can be proportional to the current displacement.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Comparison (A : Module.End ℝ E) (a : ℕ → ℝ) (T : ℕ) (η ρ : ℝ)
    (x u : ℕ → E) : Prop where
  start : ‖x 0‖ ≤ ρ
  noise : ∀ k ≤ T, ‖u k‖ ≤ ρ
  drift : ∀ k < T, ∃ e : E, ‖e‖ ≤ η * ‖x k‖ ∧
    x (k+1) - u (k+1) = x k - u k + a k • (A (x k) + e)

def adjusted (a : ℕ → ℝ) (c : ℝ) (x u : ℕ → E) (k : ℕ) :=
  discount a c k • (x k - u k)

variable {a : ℕ → ℝ} {c : ℝ} {A : Module.End ℝ E} {η ρ : ℝ}
    {x u : ℕ → E} {T : ℕ}

theorem adjusted_step (hc : 0 < c) (ha : ∀ k, 0 < a k) (k : ℕ) {e : E}
    (hs : x (k+1) - u (k+1) = x k - u k + a k • (A (x k) + e)) :
    adjusted a c x u (k+1) = adjusted a c x u k +
      rescaled a c k • (A (adjusted a c x u k) + (-c) • adjusted a c x u k +
        discount a c k • (A (u k) + e)) := by
  let d := discount a c k
  let b := rescaled a c k
  have he : b * d = discount a c (k+1) * a k := by
    unfold b d rescaled
    rw [discount]
    ring
  have hd : d + b * (-c * d) = discount a c (k+1) := by
    have h := discount_step hc ha k
    change discount a c (k+1) * (1 + c * a k) = d at h
    linarith only [h,congrArg (fun y => c*y) he]
  unfold adjusted
  rw [hs,smul_add,smul_smul,map_smul,map_sub]
  have hid : d • (A (x k) - A (u k)) + -c • d • (x k - u k) +
      d • (A (u k) + e) = -c • d • (x k - u k) + d • (A (x k) + e) := by
    rw [add_comm _ (-c • _),add_assoc,← smul_add,← add_assoc (A (x k) - A (u k)),sub_add_cancel]
  rw [hid,smul_add (rescaled a c k),← add_assoc,smul_smul (-c),smul_smul,smul_smul,
    ← add_smul,hd,he]

theorem adjusted_bound (hc : 0 < c) (ha : ∀ k, 0 < a k)
    (h : Comparison A a T η ρ x u) {k : ℕ} (hk : k ≤ T) :
    ‖adjusted a c x u k‖ ≤ discount a c k * ‖x k‖ + ρ ∧
    discount a c k * ‖x k‖ ≤ ‖adjusted a c x u k‖ + ρ := by
  rw [adjusted,norm_smul,Real.norm_of_nonneg (discount_pos hc ha _).le]
  have hn := (mul_le_of_le_one_left (norm_nonneg (u k)) (discount_le hc ha k)).trans (h.noise k hk)
  have he (y v : E) (hu : y = v + u k) :
      discount a c k * ‖y‖ ≤ discount a c k * ‖v‖ + ρ := by
    rw [hu]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (discount_pos hc ha k).le).trans ?_
    rw [mul_add]
    exact add_le_add_right hn _
  constructor
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (discount_pos hc ha k).le).trans ?_
    rw [mul_add]
    exact add_le_add_right hn _
  · exact he _ _ (sub_add_cancel _ _).symm

variable [FiniteDimensional ℝ E]

theorem adjusted_window (hc : 0 < c) (ha : ∀ k, 0 < a k) (hη : 0 ≤ η)
    (h : Comparison A a T η ρ x u) {M : ℝ} (hm : ∀ k ≤ T, discount a c k * ‖x k‖ ≤ M) :
    Discrete A (-c) (‖LinearMap.toContinuousLinearMap A‖ * ρ + η * M) (rescaled a c) T
      (adjusted a c x u) := by
  refine ⟨fun k _ => rescaled_pos hc ha k,fun k hk => ?_⟩
  obtain ⟨e,he,hs⟩ := h.drift k hk
  refine ⟨_,?_,adjusted_step hc ha k hs⟩
  rw [norm_smul,Real.norm_of_nonneg (discount_pos hc ha _).le]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (discount_pos hc ha _).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_of_le_one_left (norm_nonneg _) (discount_le hc ha _)).trans ?_
    exact ((LinearMap.toContinuousLinearMap A).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h.noise _ hk.le) (norm_nonneg _))
  · refine (mul_le_mul_of_nonneg_left he (discount_pos hc ha _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hm _ hk.le) hη

end CQL.Avoidance
