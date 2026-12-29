module

public import CQL.Core.HarmonicIdentities
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Nth

/-!
# Calendar time and class visits

Appendix A, Lemma A.3 and (A.6)–(A.7), lines 228–264, PDF pp. 49–50.
The finite change of time includes visits at which the innovation happens to vanish.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace CQL.Probability

variable {S : Type*} [DecidableEq S]

theorem visitsBefore_eq_count (c : ℕ → S) (s : S) (n : ℕ) :
    visitsBefore c n s = Nat.count (fun k => c k = s) n :=
  (Nat.count_eq_card_filter_range _ _).symm

/-- Sum over the actual visits in a finite prefix, allowing the summand to depend on
both the calendar date and the number of previous visits. -/
theorem sum_atVisits (c : ℕ → S) (s : S) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, visitIndicator c k s * f k (visitsBefore c k s) =
      ∑ j ∈ Finset.range (visitsBefore c n s), f (Nat.nth (fun k => c k = s) j) j := by
  simp only [visitsBefore_eq_count]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    by_cases h : c n = s
    · simp [visitIndicator, h, Finset.sum_range_succ, Nat.nth_count (p := fun k => c k = s) h]
    · simp [visitIndicator, h]

/-- The deterministic square-gain budget over successive visits. -/
theorem summable_visitGain_sq (κ : ℝ) (hκ : 0 < κ) :
    Summable (fun j : ℕ => 1 / (κ + (j : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_add_rpow (κ + 1) 2).2 (by norm_num)
  apply h.congr
  intro j
  rw [abs_of_pos (by positivity), ← Real.rpow_natCast]
  norm_cast
  ring_nf

theorem sum_visitGain_sq_le (κ : ℝ) (hκ : 0 < κ) (c : ℕ → S) (s : S) (n : ℕ) :
    ∑ k ∈ Finset.range n, visitIndicator c k s * (1 / (κ + (visitsBefore c k s : ℝ) + 1) ^ 2) ≤
      ∑' j : ℕ, 1 / (κ + (j : ℝ) + 1) ^ 2 := by
  rw [sum_atVisits c s (fun _ j => 1 / (κ + (j : ℝ) + 1) ^ 2)]
  exact (summable_visitGain_sq κ hκ).sum_le_tsum _ fun _ _ => by positivity

/-- Kronecker's step for the reindexed actual visits in (A.7).
Visit `i+1` contributes denominator `κ+i+1`; after `n` visits the denominator is `κ+n`. -/
theorem kronecker_visitNumber (κ : ℝ) (hκ : 0 < κ) (z : ℕ → ℝ) {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, z i / (κ + (i : ℝ) + 1)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, z i) / (κ + (n : ℝ))) atTop (𝓝 0) := by
  let q (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, z i / (κ + (i : ℝ) + 1)
  have step (n : ℕ) : q (n + 1) = q n + z n / (κ + (n : ℝ) + 1) := Finset.sum_range_succ _ _
  have sum_eq (n : ℕ) :
      ∑ i ∈ Finset.range n, z i = (κ + (n : ℝ)) * q n - ∑ i ∈ Finset.range n, q i := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      rw [Finset.sum_range_succ (f := z), ih, Finset.sum_range_succ (f := q), step,
        Nat.cast_succ, ← add_assoc κ]
      have hd := (add_pos (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg n)) zero_lt_one).ne'
      field_simp [hd]
      ring
  have hq : Tendsto q atTop (𝓝 l) := h
  have ratio : Tendsto (fun n : ℕ => (n : ℝ) / (κ + (n : ℝ))) atTop (𝓝 1) := by
    simpa only [add_comm κ] using tendsto_natCast_div_add_atTop κ
  have hdifference := hq.sub (ratio.mul hq.cesaro)
  rw [one_mul, sub_self] at hdifference
  apply hdifference.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [sum_eq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd : κ + (n : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _)).ne'
  change q n - (n : ℝ) / (κ + (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, q i) = _
  field_simp [hn', hd]


/-- Chronological convergence gives the normalized noise limit on the infinite-visit
event, with the calendar denominator evaluated strictly before the current period. -/
theorem visitAverage_of_series (κ : ℝ) (hκ : 0 < κ) (c : ℕ → S) (s : S) (z : ℕ → ℝ)
    {l : ℝ} (hs : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      visitIndicator c k s * z k / (κ + (visitsBefore c k s : ℝ) + 1)) atTop (𝓝 l))
    (hN : Tendsto (fun n => visitsBefore c n s) atTop atTop) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, visitIndicator c k s * z k) /
      (κ + (visitsBefore c n s : ℝ))) atTop (𝓝 0) := by
  let p := fun k => c k = s
  have hcount : Tendsto (Nat.count p) atTop atTop := by
    simpa only [visitsBefore_eq_count, p] using hN
  have hinf : (Set.ofPred p).Infinite := by
    intro hfin
    obtain ⟨n, hn⟩ := (hcount.eventually_gt_atTop hfin.toFinset.card).exists
    exact hn.not_ge (Nat.count_le_card hfin n)
  have hdates := (Nat.nth_strictMono hinf).tendsto_atTop
  have hweight (n : ℕ) := sum_atVisits c s (fun k j => z k / (κ + (j : ℝ) + 1)) n
  simp_rw [mul_div_assoc] at hs
  have hvisit : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      z (Nat.nth p j) / (κ + (j : ℝ) + 1)) atTop (𝓝 l) := by
    apply (hs.comp hdates).congr
    intro n
    refine (hweight (Nat.nth p n)).trans ?_
    have heq : visitsBefore c (Nat.nth p n) s = n :=
      (visitsBefore_eq_count _ _ _).trans (Nat.count_nth_of_infinite hinf n)
    rw [heq]
  apply ((kronecker_visitNumber κ hκ _ hvisit).comp hN).congr
  intro n
  exact congrArg (· / (κ + (visitsBefore c n s : ℝ)))
    (sum_atVisits c s (fun k _ => z k) n).symm

end CQL.Probability
