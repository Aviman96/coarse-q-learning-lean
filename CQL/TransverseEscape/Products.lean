module

public import CQL.TransverseEscape.Predictable

/-!
# Ordered products and predictable inverses

December 24, Appendix A, lines 2628–2633.
The forward product acts by the most recent step on the left. Its
inverse takes the most recent inverse on the right. Both cancellation
identities hold pathwise, without any commutation hypothesis.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {n k : ℕ} {B : ℕ → Ω → U →L[ℝ] U}

def forward (n : ℕ) (B : ℕ → Ω → U →L[ℝ] U) : ℕ → Ω → U →L[ℝ] U
  | 0, _ => ContinuousLinearMap.id ℝ U
  | k+1, x => if n ≤ k then (B k x).comp (forward n B k x) else ContinuousLinearMap.id ℝ U

def discount (n : ℕ) (B : ℕ → Ω → U →L[ℝ] U) : ℕ → Ω → U →L[ℝ] U
  | 0, _ => ContinuousLinearMap.id ℝ U
  | k+1, x => if n ≤ k then (discount n B k x).comp (B k x).inverse else ContinuousLinearMap.id ℝ U

theorem forward_start (hn : k ≤ n) (x : Ω) : forward n B k x = ContinuousLinearMap.id ℝ U := by
  cases k with
  | zero => rfl
  | succ k => rw [forward, ite_eq_right (by omega)]

theorem discount_start (hn : k ≤ n) (x : Ω) : discount n B k x = ContinuousLinearMap.id ℝ U := by
  cases k with
  | zero => rfl
  | succ k => rw [discount, ite_eq_right (by omega)]

theorem forward_step (hn : n ≤ k) (x : Ω) :
    forward n B (k+1) x = (B k x).comp (forward n B k x) := by
  rw [forward, ite_eq_left hn]

theorem discount_step (hn : n ≤ k) (x : Ω) :
    discount n B (k+1) x = (discount n B k x).comp (B k x).inverse := by
  rw [discount, ite_eq_left hn]

theorem products_cancel (hi : ∀ k ≥ n, ∀ x, (B k x).IsInvertible) (k : ℕ) (x : Ω) :
    (∀ v, forward n B k x (discount n B k x v) = v) ∧
    (∀ v, discount n B k x (forward n B k x v) = v) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    by_cases hk : n ≤ k
    · rw [forward_step hk, discount_step hk]
      constructor
      · intro v
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih.1,
          (hi k hk x).self_apply_inverse]
      · intro v
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          (hi k hk x).inverse_apply_self, ih.2]
    · rw [forward_start (by omega), discount_start (by omega)]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem discount_known [FiniteDimensional ℝ U] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (hb : ∀ k ≥ n, StronglyMeasurable[ℱ k] (B k))
    (hi : ∀ k ≥ n, ∀ x, (B k x).IsInvertible) (k : ℕ) :
    StronglyMeasurable[ℱ k] (discount n B (k+1)) := by
  induction k with
  | zero =>
    by_cases hn : n ≤ 0
    · have h : discount n B (0+1) = fun x => (B 0 x).inverse := by
        funext x
        rw [discount_step hn, discount_start (Nat.zero_le _)]
        rfl
      rw [h]
      exact inverse_known (hb 0 hn) (hi 0 hn)
    · rw [show discount n B (0+1) = _ from funext (discount_start (B := B) (k := 1)
        (n := n) (by omega))]
      exact stronglyMeasurable_const
  | succ k ih =>
    by_cases hn : n ≤ k+1
    · rw [show discount n B (k+1+1) = _ from funext (discount_step (B := B) hn)]
      exact compose_known (ih.mono (ℱ.mono (Nat.le_succ _)))
        (inverse_known (hb _ hn) (hi _ hn))
    · rw [show discount n B (k+1+1) = _ from funext
        (discount_start (B := B) (k := k+1+1) (n := n) (by omega))]
      exact stronglyMeasurable_const

end CQL.TransverseEscape
