module

public import CQL.TransverseEscape.VarianceFloor
public import CQL.TransverseEscape.Moments
public import CQL.TransverseEscape.SmallBall

/-!
# Conditional estimates on histories with low early exit probability

December 24, Appendix A, lines 2631–2655. The survival event includes
the doubled date. Equality at the one-half threshold can be handled by
either case. The shifted probability uses the actual initial coordinate
on entry, with no global moment assumption on that coordinate.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape
open Set Filter MeasureTheory

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {χ d K c C : ℝ}
    {B : ℕ → Ω → U →L[ℝ] U} {V D : ℕ → Ω → U}

/-- The event in the variance lower bound is exactly the event where the
conditional probability of an exit by date `2n` is at most one half. -/
theorem survival_iff_low_exit (hh : ∀ i, MeasurableSet[ℱ i] (H i)) :
    ∀ᵐ x ∂P, x ∈ survivalHistory P ℱ H n ↔
      P[((alive H n (2*n))ᶜ).indicator (fun _ => (1:ℝ)) | ℱ n] x ≤ 1/2 := by
  let E := alive H n (2*n)
  let f := fun _ : Ω => (1:ℝ)
  have he : MeasurableSet E := (ℱ.le _) _ (alive_known hh _ _)
  have hi : Integrable f P := integrable_const _
  filter_upwards [condExp_add (hi.indicator he.compl) (hi.indicator he) (ℱ n)] with x hx
  rw [E.indicator_compl_add_self, condExp_of_stronglyMeasurable (ℱ.le n)
    stronglyMeasurable_const hi, Pi.add_apply] at hx
  change (1:ℝ) = _ + _ at hx
  change 1/2 ≤ P[E.indicator f | ℱ n] x ↔ P[(Eᶜ).indicator f | ℱ n] x ≤ 1/2
  constructor <;> intro ha <;> linarith only [hx, ha]

/-- Joint almost sure and mean-square convergence and all three conditional
moment inequalities for the discounted, stopped martingale. -/
theorem Rates.discounted_witness [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (h : Rates ℱ H n B χ d K) (hn : 1 ≤ n) (hχ : χ ≤ n) (hc : 0 < c) (hC : 0 < C)
    (hv : ∀ i, MomentBounds P (ℱ i) (ℱ (i+1)) (V i) C)
    (ht : ∀ i, ∀ᵐ x ∂P, ‖V i x‖ ≤ C * truncationLevel i)
    (hl : ∀ i ≥ n, ∀ᵐ x ∂P, x ∈ H i → c ≤ P[fun y => ‖V i y‖^2 | ℱ i] x) :
    ∃ M, DiscountedLimit P ℱ n (increment H n χ B V) (max C (C^2)) M ∧
      ∀ᵐ x ∂P, x ∈ survivalHistory P ℱ H n →
        varianceFloor c K / (n:ℝ) ≤ P[fun y => ‖M y‖^2 | ℱ n] x := by
  have hs := h.steps hn hC hv ht
  obtain ⟨M, hm⟩ := hs.exists_limit
  refine ⟨M, hm, hm.lower survival_known ?_⟩
  intro k hk
  have hk' := (Finset.mem_Ico.mp hk).1
  exact h.variance_floor hn hχ hc hk (hv k).moment (hs.memLp k hk') (hl k hk')

/-- Localize the shift to an initial history, then remove the indicator
inside the conditional probability on that history. -/
theorem DiscountedLimit.smallBall_on_entry [CompleteSpace U] {G T : Set Ω} {M Y : Ω → U}
    (h : DiscountedLimit P ℱ n D K M) (hn : 1 ≤ n) (hc : 0 < c)
    (hY : StronglyMeasurable[ℱ n] Y) (hT : MeasurableSet[ℱ n] T)
    (hC : 0 ≤ C) (hB : ∀ x ∈ T, ‖Y x‖ ≤ C)
    (hLow : ∀ᵐ x ∂P, x ∈ G → c / (n:ℝ) ≤ P[fun y => ‖M y‖^2 | ℱ n] x) :
    ∀ᵐ x ∂P, x ∈ T → x ∈ G → smallBallMass c K ≤
      P[({y | smallBallRadius c / Real.sqrt n ≤ ‖Y y + M y‖}.indicator
        (fun _ => (1:ℝ))) | ℱ n] x := by
  let Z := T.indicator Y
  let I := fun W : Ω → U =>
    {y | smallBallRadius c / Real.sqrt n ≤ ‖W y + M y‖}.indicator (fun _ => (1:ℝ))
  have hz : StronglyMeasurable[ℱ n] Z := hY.indicator hT
  have hb : ∀ᵐ x ∂P, ‖Z x‖ ≤ C := by
    refine .of_forall fun x => ?_
    unfold Z
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      exact hB x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact hC
  have hi (W : Ω → U) (hw : StronglyMeasurable[ℱ n] W) : Integrable (I W) P :=
    (integrable_const _).indicator₀ (aestronglyMeasurable_const.nullMeasurableSet_le
      ((hw.mono (ℱ.le n)).aestronglyMeasurable.add h.memLp_two.aestronglyMeasurable).norm)
  have he : T.indicator (I Z) = T.indicator (I Y) := by
    funext x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [I, indicator, mem_ofPred_eq, Z, hx, ↓reduceIte]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  filter_upwards [h.smallBall hn hc hz hb hLow, condExp_indicator (hi Z hz) hT,
    condExp_indicator (hi Y hY) hT] with x hs hu hv hx hg
  rw [he, hv, indicator_of_mem hx, indicator_of_mem hx] at hu
  exact (hs hg).trans_eq hu.symm

end CQL.TransverseEscape
