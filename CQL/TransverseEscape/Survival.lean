module

public import CQL.TransverseEscape.Scaled

/-!
# Splitting histories at the doubled date

December 24, Appendix A, lines 2634–2641.
Either survival through date `2n` has conditional probability at least
one half, or eventual exit already has probability at least one half.
In the first case the forward product recovers a lower bound for each
discounted increment from the unscaled noise on survival.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {n k : ℕ} {χ d K C c : ℝ} {B : ℕ → Ω → U →L[ℝ] U} {V : ℕ → Ω → U}

theorem Rates.recover (h : Rates ℱ H n B χ d K) (hn : 1 ≤ n) (hχ : χ ≤ n)
    (hk : k ∈ Finset.Ico n (2*n)) (x : Ω) :
    (alive H n k).indicator (fun y => ‖V k y‖^2) x ≤
      (3*(n:ℝ)*Real.exp K)^2 * ‖increment H n χ B V k x‖^2 := by
  by_cases hx : x ∈ alive H n k
  · rw [indicator_of_mem hx, ← mul_pow]
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
    have hg := gain_pos h.prior k
    have hp := h.prior.trans_le hχ
    have hq := (div_le_iff₀ (by positivity : 0 < 3*(n:ℝ))).mp (gain_lower h.prior hχ hu)
    have he := forward_window h.prior h.bound.le h.upper hn
      (hl.trans (Nat.le_succ k)) (show k+1 ≤ 2*n from hu) x
    have hf : ‖V k x‖ ≤ Real.exp K * ‖discount n B (k+1) x (V k x)‖ := by
      calc
        ‖V k x‖ = ‖forward n B (k+1) x (discount n B (k+1) x (V k x))‖ :=
          congrArg norm ((products_cancel h.invertible _ x).1 _).symm
        _ ≤ _ := ((forward n B (k+1) x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [increment_eq, stoppedNoise, indicator_of_mem hx, norm_smul, Real.norm_of_nonneg hg.le]
    refine hf.trans ?_
    have hm := le_mul_of_one_le_left
      (show 0 ≤ Real.exp K * ‖discount n B (k+1) x (V k x)‖ by positivity) hq
    exact hm.trans_eq (by ring)
  · rw [indicator_of_notMem hx]
    positivity

variable {P : Measure Ω} [IsProbabilityMeasure P]

def survivalHistory (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → Set Ω) (n : ℕ) :
    Set Ω := {x | 1/2 ≤ P[(alive H n (2*n)).indicator (fun _ => (1:ℝ)) | ℱ n] x}

omit [IsProbabilityMeasure P] in
theorem survival_known : MeasurableSet[ℱ n] (survivalHistory P ℱ H n) :=
  measurableSet_le measurable_const stronglyMeasurable_condExp.measurable

theorem early_exit (hh : ∀ i, MeasurableSet[ℱ i] (H i)) :
    ∀ᵐ x ∂P, x ∉ survivalHistory P ℱ H n →
      1/2 ≤ P[((remains H n)ᶜ).indicator (fun _ => (1:ℝ)) | ℱ n] x := by
  let f : Ω → ℝ := fun _ => 1
  let E := alive H n (2*n)
  let A := (remains H n)ᶜ
  have he : MeasurableSet E := (ℱ.le _) _ (alive_known hh _ _)
  have ha : MeasurableSet A := (remains_known hh n).compl
  have h1 : Integrable f P := integrable_const _
  have hx : f ≤ᵐ[P] E.indicator f + A.indicator f := by
    refine .of_forall fun x => ?_
    by_cases h : x ∈ E
    · rw [Pi.add_apply, indicator_of_mem h]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _)
    · have h' : x ∈ A := fun hx => h (remains_alive _ _ _ hx)
      rw [Pi.add_apply, indicator_of_notMem h, indicator_of_mem h', zero_add]
  have hb := h1.indicator he
  have hc := h1.indicator ha
  filter_upwards [condExp_mono (m := ℱ n) h1 (hb.add hc) hx, condExp_add hb hc (ℱ n)]
    with x h h' hg
  rw [h', Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const h1] at h
  change ¬ (1/2:ℝ) ≤ P[E.indicator f | ℱ n] x at hg
  change (1:ℝ) ≤ _ + _ at h
  change (1/2:ℝ) ≤ P[A.indicator f | ℱ n] x
  linarith

end CQL.TransverseEscape
