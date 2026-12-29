module

public import CQL.TransverseEscape.Survival

/-!
# Telescoping the stopped transverse recursion

December 24, Appendix A, lines 2656–2660.
Multiplying each step by the next inverse product cancels its drift
matrix. Finite sums retain the terminal value. The sum of the error
norms bounds every partial sum of the discounted errors.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {n k : ℕ} {χ d K r : ℝ} {B : ℕ → Ω → U →L[ℝ] U} {V : ℕ → Ω → U}
    {W : ℕ → Ω → E} {Y : E → U} {A : E → U →L[ℝ] U}

def weightedError (n : ℕ) (B : ℕ → Ω → U →L[ℝ] U) (R : ℕ → Ω → U)
    (k : ℕ) (x : Ω) : U :=
  discount n B (k+1) x (R k x)

theorem telescope_step (h : Rates ℱ H n (stepMatrix H n χ A W) χ d K)
    (hk : n ≤ k) (x : Ω) :
    let B := stepMatrix H n χ A W
    let R := errorStep H n χ Y A W V
    let T := stoppedValue H n Y W
    discount n B (k+1) x (T (k+1) x) =
      discount n B k x (T k x) + increment H n χ B V k x + weightedError n B R k x := by
  intro B R T
  have he : T (k+1) x = B k x (T k x) + gain χ k • stoppedNoise H n V k x + R k x := by
    unfold R errorStep
    dsimp only [T, B]
    abel
  have hc : discount n B (k+1) x (B k x (T k x)) = discount n B k x (T k x) := by
    rw [discount_step hk, ContinuousLinearMap.comp_apply, (h.invertible k hk x).inverse_apply_self]
  rw [he, map_add, map_add, hc, map_smul, increment_eq, weightedError]

theorem telescope (h : Rates ℱ H n (stepMatrix H n χ A W) χ d K)
    (hk : n ≤ k) (x : Ω) :
    let B := stepMatrix H n χ A W
    let R := errorStep H n χ Y A W V
    let T := stoppedValue H n Y W
    discount n B k x (T k x) = Y (W n x) + discountedPartial n (increment H n χ B V) k x +
      discountedPartial n (weightedError n B R) k x := by
  intro B R T
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [discount_start le_rfl, T, stoppedValue, stopped_date_start, ContinuousLinearMap.id_apply,
      discountedPartial, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ k hk ih =>
    rw [telescope_step (V := V) (Y := Y) h hk x, ih]
    simp only [discountedPartial, Finset.sum_Ico_succ_top hk]
    abel

theorem Rates.error_sum_le (h : Rates ℱ H n B χ d K) {R : ℕ → Ω → U} {x : Ω}
    (hs : Summable (fun j : ℕ => if n ≤ j then ‖R j x‖ else 0)) (k : ℕ) :
    ‖discountedPartial n (weightedError n B R) k x‖ ≤ normTotal n R x := by
  refine le_trans (norm_sum_le _ _) ?_
  have h0 (j : ℕ) : 0 ≤ if n ≤ j then ‖R j x‖ else 0 := by split <;> positivity
  refine le_trans ?_ (hs.sum_le_tsum (Finset.Ico n k) (fun i _ => h0 i))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [ite_eq_left (Finset.mem_Ico.mp hi).1]
  exact ((discount n B (i+1) x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (discount_contracts h.contracts _ _))

end CQL.TransverseEscape
