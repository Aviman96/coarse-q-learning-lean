module

public import CQL.TransverseEscape.DoubledDate
public import CQL.TransverseEscape.Terminal

/-!
# Uniform probability of an eventual exit

December 24, Appendix A, lines 2634–2662.
On histories with high survival probability the conditional lower
variance yields a small-ball estimate. Use the actual transverse
coordinate on initial entry and zero elsewhere. Conditional Markov
bounds the competing error probability. On the other histories early
exit alone suffices.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {H : ℕ → Set Ω}
    {n : ℕ} {χ d K c C : ℝ} {V : ℕ → Ω → U}
    {W : ℕ → Ω → E} {Y : E → U} {A : E → U →L[ℝ] U}
    {P : Measure Ω} [IsProbabilityMeasure P]

def exitBudget (c C K : ℝ) :=
  smallBallRadius (varianceFloor c K) * smallBallMass (varianceFloor c K) (max C (C^2)) / 2

def exitMass (c C K : ℝ) := min (1/2) (smallBallMass (varianceFloor c K) (max C (C^2)) / 2)

theorem exitBudget_pos (hc : 0 < c) (C K : ℝ) : 0 < exitBudget c C K :=
  div_pos (mul_pos (smallBallRadius_pos (varianceFloor_pos hc _))
    (smallBallMass_pos (varianceFloor_pos hc _) _)) (by norm_num)

theorem exitMass_pos (hc : 0 < c) (C K : ℝ) : 0 < exitMass c C K :=
  lt_min (by norm_num) (div_pos (smallBallMass_pos (varianceFloor_pos hc _) _) (by norm_num))

theorem Rates.exit_probability (h : Rates ℱ H n (stepMatrix H n χ A W) χ d K)
    (hn : 1 ≤ n) (hχ : χ ≤ n) (hc : 0 < c) (hC : 0 < C)
    (hv : ∀ i, MomentBounds P (ℱ i) (ℱ (i+1)) (V i) C)
    (ht : ∀ i, ∀ᵐ x ∂P, ‖V i x‖ ≤ C * truncationLevel i)
    (hl : ∀ i ≥ n, ∀ᵐ x ∂P, x ∈ H i → c ≤ P[fun y => ‖V i y‖^2 | ℱ i] x)
    (hy : ∀ i, ∀ x ∈ H i, ‖Y (W i x)‖ ≤ K)
    (ha : StronglyMeasurable[ℱ n] (fun x => Y (W n x)))
    (herr : let R := errorStep H n χ Y A W V
            (∀ᵐ x ∂P, Summable (fun k : ℕ => if n ≤ k then ‖R k x‖ else 0)) ∧
            Integrable (normTotal n R) P ∧ ∀ᵐ x ∂P,
              P[normTotal n R | ℱ n] x ≤ exitBudget c C K / Real.sqrt (n : ℝ)) :
    ∀ᵐ x ∂P, exitMass c C K ≤ P[((remains H n)ᶜ).indicator (fun _ => (1:ℝ)) | ℱ n] x := by
  let R := errorStep H n χ Y A W V
  let T := normTotal n R
  let Z := (H n).indicator fun x => Y (W n x)
  let G := survivalHistory P ℱ H n
  let u := varianceFloor c K
  let b := max C (C^2)
  obtain ⟨M, hm, hm'⟩ := h.discounted_witness hn hχ hc hC hv ht hl
  have hz : StronglyMeasurable[ℱ n] Z := ha.indicator (h.known n)
  have hz' : ∀ᵐ x ∂P, ‖Z x‖ ≤ K := by
    refine .of_forall fun x => ?_
    unfold Z
    by_cases hx : x ∈ H n
    · rw [indicator_of_mem hx]
      exact hy n x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact h.bound.le
  obtain ⟨hsum, hint, hcond⟩ := herr
  have ht0 : ∀ᵐ x ∂P, 0 ≤ T x := by
    refine .of_forall fun x => tsum_nonneg fun k => ?_
    split <;> positivity
  have he : ∀ᵐ x ∂P, x ∈ G →
      smallBallMass u b / 2 ≤ P[((remains H n)ᶜ).indicator (fun _ => (1:ℝ)) | ℱ n] x := by
    refine hm.smallBall_exit hn (varianceFloor_pos hc _) hz hz' hm' survival_known
      (remains_known h.known n).compl hint ht0 ?_ ?_
    · filter_upwards [hcond] with x hx _
      exact hx.trans_eq (by unfold exitBudget; ring)
    · filter_upwards [hm.ae, hsum] with x hx hu _ ha'
      have hi : x ∈ remains H n := not_not.mp ha'
      unfold Z
      rw [indicator_of_mem (hi n le_rfl)]
      exact (no_exit_bound h hy hi hx hu).2
  filter_upwards [he, early_exit (P := P) (n := n) h.known] with x hx hx'
  by_cases hg : x ∈ G
  · exact (min_le_right _ _).trans (hx hg)
  · exact (min_le_left _ _).trans (hx' hg)

end CQL.TransverseEscape
