module

public import CQL.Core.Reduction
public import CQL.Probability.VisitSums

/-! Appendix A.4, lines 300–311, physical PDF p. 50. A uniform lower
estimate on a fixed valuation ball and gain sums indexed by actual visits. -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology

namespace CQL.Probability

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem logit_ball_lower (β : Sensitivity) (v : Valuation S) {B : ℝ}
    (hb : ‖v‖ ≤ B) {w : Finset S} {s : S} (hs : s ∈ w) :
    Real.exp (-2 * (β : ℝ) * B) / Fintype.card S ≤ logit β v w s := by
  let : Nonempty S := ⟨s⟩
  have hn : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hv (t : S) : |v t| ≤ B := (norm_le_pi_norm v t).trans hb
  have den : logitDenom β v w ≤ (Fintype.card S : ℝ) * Real.exp (β * B) := by
    calc
      _ ≤ ∑ _ ∈ w, Real.exp (β * B) := Finset.sum_le_sum fun t _ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hv t)).2 β.property)
      _ = (w.card : ℝ) * Real.exp (β * B) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (Real.exp_pos _).le
  have num : Real.exp (-(β * B)) ≤ Real.exp (β * v s) :=
    Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (abs_le.mp (hv s)).1 β.property)
  rw [logit_of_mem _ _ hs]
  calc
    _ = Real.exp (-(β * B)) / ((Fintype.card S : ℝ) * Real.exp (β * B)) := by
      rw [show -2 * (β : ℝ) * B = -(β * B) - β * B by ring, Real.exp_sub]; ring
    _ ≤ _ := div_le_div₀ (Real.exp_pos _).le num (denom_pos β v ⟨s, hs⟩) den

/-- The manuscript's explicit floor uses the number of retained classes and the
corresponding availability, including when physical data carry unused labels. -/
theorem physicalPropensity_lower {A : Type*} [Fintype A] [DecidableEq A]
    (D : ObjectiveModel A S) (β : Sensitivity) (v : Valuation S) (B : ℝ)
    (hb : ‖D.restrictValuation v‖ ≤ B) (s : D.ActiveClass) :
    let b := availability D.reducedTree s / (Fintype.card D.ActiveClass : ℝ) * Real.exp (-2 * (β : ℝ) * B)
    0 < b ∧ b ≤ D.physicalPropensity β v s.val := by
  let : Nonempty D.ActiveClass := ⟨s⟩
  have hn : (0:ℝ) < Fintype.card D.ActiveClass := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨mul_pos (div_pos (availability_pos _ _) hn) (Real.exp_pos _), ?_⟩
  change _ ≤ D.restrictValuation (D.physicalPropensity β v) s
  rw [← D.propensity_reduce]
  change availability D.reducedTree s / _ * _ ≤ ∑ ω ∈ menusFor D.reducedTree.support s,
    D.reducedTree.parameters.mass ω * logit β (D.restrictValuation v) ω.val s
  rw [div_mul_eq_mul_div, mul_div_assoc, availability, Finset.sum_mul]
  exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
    (logit_ball_lower β (D.restrictValuation v) hb (mem_menusFor.mp hω)) (D.reducedTree.parameters.mass_pos ω).le

omit [Fintype S] in
/-- On all schedules the square gains are summable. On an infinite-visit schedule
the calendar partial sums of the gains themselves tend to positive infinity. -/
theorem effectiveGain_sums (κ : Prior S) (c : ℕ → S) (s : S) :
    (Tendsto (fun k => visitsBefore c k s) atTop atTop →
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, visitIndicator c k s * gain κ c k s) atTop atTop) ∧
    Summable (fun k => (visitIndicator c k s * gain κ c k s)^2) := by
  have hk := κ.property s
  constructor
  · intro hc
    let b (j : ℕ) := 1 / (κ.val s + (j : ℝ) + 1)
    have hn : ¬Summable b := by
      intro h
      have hh : Summable (fun n : ℕ => 1 / |(n:ℝ) + (κ.val s + 1)| ^ (1:ℝ)) := h.congr fun n => by
        dsimp [b]; rw [Real.rpow_one, abs_of_pos (by positivity)]; ring
      exact (lt_irrefl (1:ℝ)) ((Real.summable_one_div_nat_add_rpow _ _).1 hh)
    have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := b) (fun n => by dsimp [b]; positivity)).mp hn
    apply (hdiv.comp hc).congr
    intro n
    exact (sum_atVisits c s (fun _ j => b j) n).symm
  · apply summable_of_sum_range_le (fun k => sq_nonneg _)
    intro n
    refine le_trans (b := ∑ k ∈ Finset.range n, visitIndicator c k s *
      (1 / (κ.val s + (visitsBefore c k s : ℝ) + 1)^2)) ?_ (sum_visitGain_sq_le _ hk c s n)
    apply Finset.sum_le_sum
    intro k _
    by_cases hc : c k = s <;> simp [visitIndicator, gain, hc]

end CQL.Probability
