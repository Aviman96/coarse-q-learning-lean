module

public import CQL.TransverseEscape.Telescope

/-!
# Vanishing of the terminal term on perpetual survival

December 24, Appendix A, lines 2656–2660.
Bound the stopped transverse coordinate only on paths that stay in the
ball. The inverse products vanish on those paths, which suffices for
the telescoping argument. No estimate on the size of an exit jump is used.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {n : ℕ} {χ d K r : ℝ} {B : ℕ → Ω → U →L[ℝ] U} {V : ℕ → Ω → U}
    {W : ℕ → Ω → E} {Y : E → U} {A : E → U →L[ℝ] U}

theorem Rates.terminal (h : Rates ℱ H n B χ d K)
    (hy : ∀ i, ∀ x ∈ H i, ‖Y (W i x)‖ ≤ K) {x : Ω} (hx : x ∈ remains H n) :
    Tendsto (fun k => discount n B k x (stoppedValue H n Y W k x)) atTop (𝓝 0) := by
  have ht := discount_vanishes h.prior h.rate
    (fun i hi => h.active i hi x (remains_alive H n i hx))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hv := ht.mul_const K
  rw [zero_mul] at hv
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [stoppedValue, (stopped_date_step hk (remains_alive H n k hx)).1]
  exact ((discount n B k x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hy k x (hx _ hk)) (norm_nonneg _))

theorem no_exit_bound (h : Rates ℱ H n (stepMatrix H n χ A W) χ d K)
    (hy : ∀ i, ∀ x ∈ H i, ‖Y (W i x)‖ ≤ K) {x : Ω} (hx : x ∈ remains H n)
    {m : U} (hm : Tendsto (fun j => discountedPartial n
      (increment H n χ (stepMatrix H n χ A W) V) j x) atTop (𝓝 m))
    (hs : Summable (fun j : ℕ => if n ≤ j then ‖errorStep H n χ Y A W V j x‖ else 0)) :
    let B := stepMatrix H n χ A W
    let R := errorStep H n χ Y A W V
    Tendsto (fun k => discountedPartial n (weightedError n B R) k x) atTop
      (𝓝 (-(Y (W n x) + m))) ∧ ‖Y (W n x) + m‖ ≤ normTotal n R x := by
  intro B R
  have ht := h.terminal hy hx
  have hlu := ht.sub (hm.const_add (Y (W n x)))
  rw [zero_sub] at hlu
  have he : Tendsto (fun k => discountedPartial n (weightedError n B R) k x) atTop
      (𝓝 (-(Y (W n x) + m))) := by
    refine hlu.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [telescope (V := V) (Y := Y) h hk x, add_sub_cancel_left]
  refine ⟨he, ?_⟩
  rw [← norm_neg (Y (W n x) + m)]
  exact le_of_tendsto he.norm (.of_forall fun j => h.error_sum_le hs j)

end CQL.TransverseEscape
