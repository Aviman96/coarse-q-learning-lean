module

public import CQL.Probability.ObjectiveVisitLaw
public import Mathlib.Topology.Order.LiminfLimsup

/-! Appendix A.4, lines 278–293, PDF p. 50. Bound the unprojected valuation
on the visit-law event before using any lower bound on sampling frequencies. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace CQL.Probability

variable {S : Type*} [DecidableEq S]

private theorem mean_path_bound (κ : Prior S) (v : Valuation S) (c : ℕ → S)
    (m : ℕ → ℝ) (s : S) (C : ℝ) (hv : |v s| ≤ C) (hm : ∀ j, |m j| ≤ C) (k : ℕ) :
    |learningValuation κ v c m k s| ≤ C := by
  rw [learningValuation_eq_sampleAverage, abs_div, abs_of_pos (prior_add_visitsBefore_pos κ c k s),
    div_le_iff₀ (prior_add_visitsBefore_pos κ c k s)]
  calc
    _ ≤ |κ.val s * v s| + ∑ j ∈ Finset.range k, |visitIndicator c j s * m j| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ κ.val s * C + ∑ j ∈ Finset.range k, visitIndicator c j s * C := by
      refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
      · rw [abs_mul, abs_of_pos (κ.property s)]
        exact mul_le_mul_of_nonneg_left hv (κ.property s).le
      · by_cases hc : c j = s <;> simp [visitIndicator, hc, hm j]
    _ = _ := by rw [← Finset.sum_mul, ← visitsBefore_eq_sum_indicator]; ring

private theorem visits_tendsto_of_infinite (c : ℕ → S) (s : S)
    (h : {j | c j = s}.Infinite) :
    Tendsto (fun k => visitsBefore c k s) atTop atTop := by
  simp only [visitsBefore_eq_count]
  exact (Nat.count_monotone _).tendsto_atTop_atTop fun n =>
    ⟨Nat.nth (fun j => c j = s) n, (Nat.count_nth_of_infinite h n).ge⟩

/-- A visit-normalized innovation limit bounds a single coordinate on an arbitrary
schedule. The implication is needed only on infinite visits. -/
theorem valuation_bound_of_visit_average (κ : Prior S) (v : Valuation S) (c : ℕ → S)
    (r m : ℕ → ℝ) (s : S) (C : ℝ) (hv : |v s| ≤ C) (hm : ∀ j, |m j| ≤ C)
    (ha : Tendsto (fun n => visitsBefore c n s) atTop atTop →
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, visitIndicator c j s * (r j - m j)) /
        (κ.val s + (visitsBefore c n s : ℝ))) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ k, |learningValuation κ v c r k s| ≤ B := by
  by_cases hf : {j | c j = s}.Finite
  · obtain ⟨n, hn⟩ := hf.bddAbove
    have hc (j : ℕ) (hj : n+1 ≤ j) : c j ≠ s := fun he => by
      have := hn (show j ∈ {i | c i = s} from he)
      omega
    have he (k : ℕ) (hk : n+1 ≤ k) :
        learningValuation κ v c r k s = learningValuation κ v c r (n+1) s := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ j hj ih => simp [learningValuation_succ, visitIndicator, hc j hj, ih]
    let b (k : ℕ) := |learningValuation κ v c r k s|
    have hbound (i : ℕ) (hi : i < n+2) : b i ≤ ∑ j ∈ Finset.range (n+2), b j :=
      Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi)
    refine ⟨∑ j ∈ Finset.range (n+2), b j, fun k => ?_⟩
    by_cases hk : n+1 ≤ k
    · rw [he k hk]; exact hbound (n+1) (by omega)
    · exact hbound k (by omega)
  · obtain ⟨B, hB⟩ := (ha (visits_tendsto_of_infinite c s hf)).norm.bddAbove_range
    refine ⟨C+B, fun k => ?_⟩
    let e := (∑ j ∈ Finset.range k, visitIndicator c j s * (r j - m j)) /
      (κ.val s + (visitsBefore c k s : ℝ))
    have he : |e| ≤ B := hB ⟨k,rfl⟩
    have decomp : learningValuation κ v c r k s = learningValuation κ v c m k s + e := by
      simp only [learningValuation_eq_sampleAverage, e, mul_sub, Finset.sum_sub_distrib, ← add_div]
      ring
    rw [decomp]
    exact (abs_add_le _ _).trans (add_le_add (mean_path_bound κ v c m s C hv hm k) he)

variable {Ω A : Type*} [Fintype A] [DecidableEq A] [Fintype S]
variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

/-- The finite bound is allowed to depend on the path. This conclusion holds even
for original labels subsequently discarded for zero availability. -/
theorem ObjectiveSampling.valuationsBounded (h : ObjectiveSampling D R X P β κ v₀)
    {M₂ : ℝ} (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∃ B : ℝ, ∀ k,
      ‖learningValuation κ v₀ (fun j => X.choice j x) (fun j => reward X j x) k‖ ≤ B := by
  filter_upwards [h.visitLaw hm] with x hx
  have coord (s : S) := valuation_bound_of_visit_average κ v₀ (fun j => X.choice j x)
    (fun j => reward X j x) (fun j => D.mean (X.arm j x)) s
    (|v₀ s| + ‖D.mean‖) (le_add_of_nonneg_right (norm_nonneg _))
    (fun j => (norm_le_pi_norm D.mean (X.arm j x)).trans (le_add_of_nonneg_left (abs_nonneg _)))
    (hx s).2
  choose B hB using coord
  have hpos (s : S) : 0 ≤ B s := (abs_nonneg _).trans (hB s 0)
  refine ⟨∑ s, B s, fun k => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => hpos s)).2 ?_⟩
  exact fun s => (hB s k).trans (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ s))

end CQL.Probability
