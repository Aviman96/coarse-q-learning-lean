module

public import CQL.Avoidance.Displacements
import Mathlib.Tactic.Linarith

/-!
# Absorbing the nonlinear error on a finite Euler window

The constants are independent of the mesh, duration and initial
displacement. A separate terminal bound need only hold after discounting.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem comparison_estimate (A : Module.End ℝ E) {c : ℝ} (hc : 0 < c)
    (hg : ∀ z ∈ A.charpoly.aroots ℂ, z.re + -c ≠ 0) :
    ∃ B > 0, ∃ δ > 0, ∃ K > 0, ∀ {a : ℕ → ℝ} {T : ℕ} {η ρ : ℝ} {x u : ℕ → E},
      (∀ k, 0 < a k) → (∀ k, a k < δ) → 0 ≤ η → B * η ≤ 1/2 →
      Comparison A a T η ρ x u → discount a c T * ‖x T‖ ≤ ρ →
      ∀ k ≤ T, discount a c k * ‖x k‖ ≤ K * ρ := by
  obtain ⟨B,hB,hb⟩ := discrete_bound A (-c) hg
  obtain ⟨δ,hδ,hd⟩ := acceptable_small (A.charpoly.aroots ℂ) c
  let L := ‖LinearMap.toContinuousLinearMap A‖
  have hL : 0 ≤ L := norm_nonneg _
  refine ⟨B,hB,δ,hδ,2*(B*(2+L)+1),by positivity,?_⟩
  intro a T η ρ x u ha hs hη hsmall h hT k hk
  have hr := (norm_nonneg _).trans h.start
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range (T+1))
    (fun s => discount a c s * ‖x s‖) ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩
  have ht := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  let M := discount a c j * ‖x j‖
  have hM : 0 ≤ M := mul_nonneg (discount_pos hc ha j).le (norm_nonneg _)
  have hm (i : ℕ) (hi : i ≤ T) : discount a c i * ‖x i‖ ≤ M :=
    hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hi : ‖adjusted a c x u 0‖ ≤ 2*ρ := by
    refine (adjusted_bound hc ha h (Nat.zero_le T)).1.trans ?_
    rw [discount,one_mul,two_mul]
    exact add_le_add_left h.start _
  have hf : ‖adjusted a c x u T‖ ≤ 2*ρ := by
    rw [two_mul]
    exact (adjusted_bound hc ha h le_rfl).1.trans (add_le_add_left hT _)
  have he : 0 ≤ L * ρ + η * M :=
    add_nonneg (mul_nonneg hL hr) (mul_nonneg hη hM)
  have hu := hb (adjusted_window hc ha hη h hm) he hi hf (fun i _ => hd a ha hs i) j ht
  have hv : M ≤ B * (2*ρ + (L*ρ + η*M)) + ρ :=
    (adjusted_bound hc ha h ht).2.trans (add_le_add_left hu _)
  refine (hm k hk).trans ?_
  linarith only [hv,mul_le_mul_of_nonneg_right hsmall hM]

end CQL.Avoidance
