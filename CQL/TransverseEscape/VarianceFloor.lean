module

public import CQL.TransverseEscape.Survival

/-!
# Conditional variance on survival

December 24, Appendix A, lines 2634–2641.
The tower property transfers the variance on the current survival
event to the initial history. The factor one half for survival and
the squared gain bound give the denominator `18 n² exp(2K)`.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {n k : ℕ} {χ d K C c : ℝ} {B : ℕ → Ω → U →L[ℝ] U} {V : ℕ → Ω → U}
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem survival_weight (hh : ∀ i, MeasurableSet[ℱ i] (H i))
    (hk : k ∈ Finset.Ico n (2*n)) (hc : 0 < c)
    {f : Ω → ℝ} (hf : Integrable f P)
    (hl : ∀ᵐ x ∂P, x ∈ H k → c ≤ P[f | ℱ k] x) :
    ∀ᵐ x ∂P, x ∈ survivalHistory P ℱ H n →
      c/2 ≤ P[(alive H n k).indicator f | ℱ n] x := by
  let I := alive H n k
  let J := alive H n (2*n)
  let a := J.indicator (fun _ => (1:ℝ))
  have hi : MeasurableSet[ℱ k] I := alive_known hh n k
  have hj : MeasurableSet J := (ℱ.le _) _ (alive_known hh n (2*n))
  have ha : Integrable a P := (integrable_const _).indicator hj
  obtain ⟨hlk, hk'⟩ := Finset.mem_Ico.mp hk
  have hw : c • a ≤ᵐ[P] P[I.indicator f | ℱ k] := by
    filter_upwards [condExp_indicator hf hi, hl] with x hx hlow
    rw [hx, Pi.smul_apply, smul_eq_mul]
    by_cases h : x ∈ J
    · have h' : x ∈ I := alive_anti H n hk'.le h
      rw [indicator_of_mem h']
      unfold a
      rw [indicator_of_mem h, mul_one]
      exact hlow (alive_now h' hlk)
    · unfold a
      rw [indicator_of_notMem h, mul_zero]
      by_cases h' : x ∈ I
      · rw [indicator_of_mem h']
        exact hc.le.trans (hlow (alive_now h' hlk))
      rw [indicator_of_notMem h']
  have hu := condExp_mono (m := ℱ n) (ha.smul c) integrable_condExp hw
  filter_upwards [hu, condExp_smul (μ := P) c a (ℱ n),
    condExp_condExp_of_le (μ := P) (f := I.indicator f) (ℱ.mono hlk) (ℱ.le k)]
    with x hx hs he hist
  rw [hs, he, Pi.smul_apply, smul_eq_mul] at hx
  change (1/2:ℝ) ≤ P[a | ℱ n] x at hist
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hist hc.le]) hx

def varianceFloor (c K : ℝ) := c / (18 * (Real.exp K)^2)

theorem varianceFloor_pos (hc : 0 < c) (K : ℝ) : 0 < varianceFloor c K := by
  unfold varianceFloor
  positivity

theorem Rates.variance_floor (h : Rates ℱ H n B χ d K) (hn : 1 ≤ n) (hχ : χ ≤ n) (hc : 0 < c)
    (hk : k ∈ Finset.Ico n (2*n)) (hv : MemLp (V k) 2 P)
    (hv' : MemLp (increment H n χ B V k) 2 P)
    (hl : ∀ᵐ x ∂P, x ∈ H k → c ≤ P[fun y => ‖V k y‖^2 | ℱ k] x) :
    ∀ᵐ x ∂P, x ∈ survivalHistory P ℱ H n →
      varianceFloor c K / (n:ℝ)^2 ≤ P[fun y => ‖increment H n χ B V k y‖^2 | ℱ n] x := by
  let f : Ω → ℝ := fun y => ‖V k y‖^2
  let g : Ω → ℝ := fun y => ‖increment H n χ B V k y‖^2
  let L := (3*(n:ℝ)*Real.exp K)^2
  have hf : Integrable f P := hv.norm.integrable_sq
  have hg : Integrable g P := hv'.norm.integrable_sq
  have hi : MeasurableSet (alive H n k) := (ℱ.le k) _ (alive_known h.known n k)
  have he : (alive H n k).indicator f ≤ᵐ[P] L • g :=
    .of_forall (h.recover (V := V) hn hχ hk)
  filter_upwards [survival_weight h.known hk hc hf hl,
    condExp_mono (m := ℱ n) (hf.indicator hi) (hg.smul L) he,
    condExp_smul (μ := P) L g (ℱ n)] with x hw hx hs hist
  rw [hs, Pi.smul_apply, smul_eq_mul] at hx
  have hp := h.prior.trans_le hχ
  have hp' : 0 < L := by unfold L; positivity
  apply le_of_mul_le_mul_left _ hp'
  refine le_trans ?_ ((hw hist).trans hx)
  unfold L varianceFloor
  apply le_of_eq
  field_simp
  ring

end CQL.TransverseEscape
