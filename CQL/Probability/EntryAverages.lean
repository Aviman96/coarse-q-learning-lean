module

public import CQL.Probability.EmpiricalWords
public import CQL.Probability.EntryHull
public import CQL.Probability.HarmonicInterpolation
public import CQL.Dynamics.SufficientCoordinates

/-! December 24, Appendix A.10, lines 2494–2515, physical pp. 57–58.
The exact calendar average and a finite prescription robust to small
perturbations of all the indicated rewards. -/

@[expose] public section
noncomputable section
open Set
open scoped Topology

namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S)

/-- The retained initial counts and their valuation-weighted totals. -/
def entryPrior (κ : Prior S) (v₀ : Valuation S) :
    Valuation D.ActiveClass × Valuation D.ActiveClass :=
  (fun s => κ.val s.val, fun s => κ.val s.val * v₀ s.val)

/-- Pathwise averaging in the two sufficient coordinates, including the
historical prior at date zero. -/
theorem sufficient_eq_entry_average (X : Draws Ω A S) (κ : Prior S)
    (v₀ : Valuation S) (x : Ω) (n : ℕ) :
    jointToSufficient (jointObservationState D X κ v₀ x n) =
      (priorMass (retainedPrior D κ) + n)⁻¹ • (entryPrior D κ v₀ +
        ∑ k ∈ Finset.range n, entryOutcome D (X.choice k x) (reward X k x)) := by
  apply Prod.ext <;> funext i
  · change retainedFrequency D κ X n x i = _
    simp only [retainedFrequency, visitsBefore_eq_sum_indicator, visitIndicator,
      Prod.smul_fst, Prod.fst_add, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      entryPrior, entryOutcome, entryBasis, smul_eq_mul, div_eq_inv_mul]
  · change retainedFrequency D κ X n x i * retainedValue D X κ v₀ n x i = _
    rw [retainedFrequency_mul_value]
    simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply,
      Pi.add_apply, entryPrior, entryOutcome, entryBasis, smul_eq_mul, div_eq_inv_mul,
      recordedTotal, indicatedReward, choiceIndicator, visitIndicator]
    simp only [mul_comm (reward X _ x)]

variable {D} {R : RewardLaws A}

private def wordAverage (κ : Prior S) (v₀ : Valuation S) {n : ℕ}
    (word : Fin n → EntryLetter D R) (r : Fin n → ℝ) :=
  (priorMass (retainedPrior D κ) + n)⁻¹ • (entryPrior D κ v₀ +
    ∑ k, entryOutcome D (word k).label (r k))

private theorem continuous_wordAverage (κ : Prior S) (v₀ : Valuation S) {n : ℕ}
    (word : Fin n → EntryLetter D R) : Continuous (wordAverage κ v₀ word) := by
  unfold wordAverage entryOutcome
  fun_prop

/-- A common bounded reward tolerance works for the entire prescribed
word. The length exceeds any specified date and is fixed before sampling. -/
theorem exists_entry_word (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    {w : Valuation D.ActiveClass × Valuation D.ActiveClass} (hw : w ∈ entryHull D R)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)} (hU : U ∈ 𝓝 w) (N : ℕ) :
    ∃ n > N, ∃ word : Fin n → EntryLetter D R, ∃ ε > 0, ∀ x ∈ wordEvent X word ε,
      jointToSufficient (jointObservationState D X κ v₀ x n) ∈ U := by
  obtain ⟨n, hn, word, ht⟩ := exists_empirical_word (EntryLetter.outcome (D := D) (R := R))
    hw (priorMass (retainedPrior D κ)) (entryPrior D κ v₀) hU N
  let r := fun k => (word k).value
  have htarget : U ∈ 𝓝 (wordAverage κ v₀ word r) := mem_interior_iff_mem_nhds.mp ht
  have hc : ContinuousAt (wordAverage κ v₀ word) r :=
    (continuous_wordAverage κ v₀ word).continuousAt
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds htarget)
  refine ⟨n, hn, word, ε, hε, fun x hx => ?_⟩
  have hlabel (k : Fin n) : X.choice k.val x = (word k).label := (hx k).2.1
  have hr : (fun k : Fin n => reward X k.val x) ∈ Metric.ball r ε :=
    (dist_pi_lt_iff hε).mpr fun k => (hx k).2.2.2
  have hmem : wordAverage κ v₀ word (fun k => reward X k.val x) ∈ U := hb hr
  rw [sufficient_eq_entry_average, ← Fin.sum_univ_eq_sum_range]
  simpa only [hlabel, wordAverage] using hmem

end CQL.Probability
