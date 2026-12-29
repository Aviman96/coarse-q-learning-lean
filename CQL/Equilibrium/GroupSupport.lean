module

public import CQL.Equilibrium.GroupThreshold

/-!
# A nonempty group closed under the positive entries of a limiting logit

For D.5, December 24. Along a subsequence choose one minimizer of the
exponential scores. Take the classes whose scores are eventually within
a finite factor of that minimum. Positive limiting probability propagates
this bound to the entire row, without taking extended-real limits.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

private theorem score_to_entry (β : Sensitivity) (v : Valuation S) (ω : Menu T.support)
    {i j : S} (hi : i ∈ ω.val) (hj : j ∈ ω.val) (a : ℝ)
    (h : a * Real.exp ((β : ℝ) * v i) ≤ Real.exp ((β : ℝ) * v j)) :
    a * logit β v ω.val i ≤ logit β v ω.val j := by
  rw [logit_of_mem _ _ hi, logit_of_mem _ _ hj, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (denom_pos β v ⟨i, hi⟩).le

private theorem entry_to_score (β : Sensitivity) (v : Valuation S) (ω : Menu T.support)
    {i j : S} (hi : i ∈ ω.val) (hj : j ∈ ω.val) {a : ℝ}
    (ha : 0 < a) (hp : a ≤ logit β v ω.val i) :
    a * Real.exp ((β : ℝ) * v j) ≤ Real.exp ((β : ℝ) * v i) := by
  have cmp : a * logit β v ω.val j ≤ logit β v ω.val i :=
    (mul_le_of_le_one_right ha.le (logit_le_one β v ω.val j)).trans hp
  rw [logit_of_mem _ _ hi, logit_of_mem _ _ hj, ← mul_div_assoc] at cmp
  exact (div_le_div_iff_of_pos_right (denom_pos β v ⟨i, hi⟩)).mp cmp

private theorem group_of_least {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    {q : ChoiceProfile T.support}
    (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q))
    {i : S} (hi : ∀ n j, u n i ≤ u n j) :
    ∃ B : Finset S, B.Nonempty ∧
      (∀ ω : Menu T.support, ∀ s ∈ B, 0 < q.val ω s → ω.val ⊆ B) ∧
      (B = univ → ∀ ω s, s ∈ ω.val → 0 < q.val ω s) := by
  classical
  let w := fun (n : ℕ) (s : S) => Real.exp ((b n : ℝ) * u n s)
  let bounded := fun s => ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ j, a * w n s ≤ w n j
  let B := univ.filter bounded
  have mem (s : S) : s ∈ B ↔ bounded s := by simp [B]
  have entry (ω : Menu T.support) (s : S) :
      Tendsto (fun n => logit (b n) (u n) ω.val s) atTop (𝓝 (q.val ω s)) :=
    ((continuous_choiceProfile_entry ω s).tendsto q).comp hq
  refine ⟨B, ⟨i, (mem i).mpr ⟨1, one_pos, .of_forall fun n j => ?_⟩⟩, ?_, ?_⟩
  · rw [one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi n j) (b n).property)
  · intro ω s hs hp t ht
    have him : s ∈ ω.val := by_contra fun hn => hp.ne' (q.of_notMem ω hn)
    obtain ⟨a, ha, he⟩ := (mem s).mp hs
    have pos := half_pos hp
    refine (mem t).mpr ⟨a * (q.val ω s / 2), mul_pos ha pos, ?_⟩
    filter_upwards [he, (entry ω s).eventually_const_lt (half_lt_self hp)] with n hn hsn
    intro j
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (entry_to_score T (b n) (u n) ω him ht pos hsn.le)
      ha.le).trans (hn j)
  · intro hu ω s hs
    obtain ⟨t, ht, hp⟩ : ∃ t ∈ ω.val, 0 < q.val ω t := by
      by_contra! h
      have := sum_nonpos h
      rw [q.sum_row ω] at this
      exact one_pos.not_ge this
    obtain ⟨a, ha, he⟩ := (mem t).mp (by rw [hu]; exact mem_univ _)
    apply (mul_pos ha hp).trans_le
    exact le_of_tendsto_of_tendsto ((entry ω t).const_mul a) (entry ω s)
      (he.mono fun n hn => score_to_entry T (b n) (u n) ω ht hs a (hn s))

theorem logit_limit_group {b : ℕ → Sensitivity} {u : ℕ → Valuation S} {q : ChoiceProfile T.support}
    (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) :
    ∃ B : Finset S, B.Nonempty ∧ containedMass T B = groupSelection T q B ∧
      (B = univ → ∀ ω s, s ∈ ω.val → 0 < q.val ω s) := by
  have hex : ∀ᶠ n in atTop, ∃ i, ∀ j, u n i ≤ u n j := .of_forall fun n => by
    obtain ⟨i, _, hi⟩ := univ.exists_min_image (u n) (classes_nonempty T)
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp hex.frequently
  obtain ⟨φ, hφ, hmin⟩ := extraction_of_frequently_atTop hi
  obtain ⟨B, hb, hclosed, hfull⟩ := group_of_least T (b := b ∘ φ) (u := u ∘ φ)
    (hq.comp hφ.tendsto_atTop) (i := i) hmin
  exact ⟨B, hb, containedMass_eq_selection T q hclosed, hfull⟩

theorem group_positive (h : Assumptions T) (strict : StrictGroups T)
    {v : Valuation S} {q : ChoiceProfile T.support} {z : ℝ}
    (hv : IsVE (shift T z) v q) (hz : groupCutoff T h < z)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S}
    (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) :
    ∀ ω s, s ∈ ω.val → 0 < q.val ω s := by
  obtain ⟨B, hb, hc, hf⟩ := logit_limit_group T hq
  obtain ⟨i, _⟩ := classes_nonempty T
  have he := group_indifference T h strict hv hz
  have hm := minimizing_of_group_bounds T h hv hz hb (v i)
    (fun s => (he i s).le) (fun s _ => he s i) hc
  exact hf (univ_of_minimizing T strict h hb hm)

end CQL.HighSingleton
