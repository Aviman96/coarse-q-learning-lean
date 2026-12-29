module

public import CQL.Equilibrium.TiedWinners
public import CQL.Equilibrium.Derivatives

/-! December 24, Appendix B.5, (B.14)–(B.15), physical p. 69.
The centered logit calculation gives an estimate for any collection of columns
of a winning row and for any collection of losing columns of any row. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {u v : Valuation S} {a : Selector T.support} {η B : ℝ}

/-- The absolute payoff residual on each supported incidence is bounded by the
focal payoff range. This includes the case of a zero range. -/
theorem abs_payoff_sub_assessment_le_span (T : ReducedTree S) (β : Sensitivity)
    (v : Valuation S) (s : S) (ω : Menu T.support) (hw : ω ∈ menusFor T.support s) :
    |payoff0 T ω.val s - assessment T β v s| ≤ payoffMax T s - payoffMin T s := by
  have hbox := assessment_mem_payoffBox T β v
  exact abs_le.mpr ⟨by linarith [payoffMin_le T s hw, hbox.2 s],
    sub_le_sub (le_payoffMax T s hw) (hbox.1 s)⟩

private theorem centered_partial_bound (T : ReducedTree S) (β : Sensitivity)
    (v : Valuation S) (s k : S) (b : ℝ) {d : ℝ}
    (hd : (∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
      |logit β v ω.val k - b|) ≤ d) :
    |fderiv ℝ (assessment T β) v (Pi.single k 1) s| ≤
      (β : ℝ) * (d * (payoffMax T s - payoffMin T s)) := by
  rw [assessment_partial_eq_centered_sub T β v s k b, abs_mul, abs_neg, abs_of_nonneg β.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (payoffMin_le_max T s)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω hω
  have hw := conditionalWeight_nonneg T β v s ω
  rw [abs_mul, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (abs_payoff_sub_assessment_le_span T β v s ω hω)
    (mul_nonneg hw (abs_nonneg _))

private theorem winner_logit_bound (ha : IsStrictSelector T.support u a)
    (hg : ∀ i j, u i < u j → η ≤ v j - v i) (β : Sensitivity)
    {s : S} (hs : s ∈ WinningClasses a) (k : S)
    (hW : (∑ ω ∈ menusFor T.support s,
      |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) ≤
        B * Real.exp (-((β : ℝ) * η))) :
    (∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω *
      |logit β v ω.val k - (if k = s then 1 else 0)|) ≤
        ((Fintype.card S : ℝ) + B) * Real.exp (-((β : ℝ) * η)) := by
  let n : ℝ := Fintype.card S
  let E := Real.exp (-((β : ℝ) * η))
  let D := menusFor T.support s
  let w := conditionalWeight T β v s
  let q := closestMenuWeight T u s
  have hw (ω : Menu T.support) : 0 ≤ w ω := conditionalWeight_nonneg T β v s ω
  have hne : 0 ≤ n * E := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∑ ω ∈ D, (w ω * (n * E) + |w ω - q ω|) := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hc : ω ∈ closestMenus T u s
      · have he := ha.logit_winner_error hg β ω k
        rw [(ha.closest_iff_wins_of_winner hs ω).mp hc] at he
        exact (mul_le_mul_of_nonneg_left he (hw ω)).trans (le_add_of_nonneg_right (abs_nonneg _))
      · have hq : q ω = 0 := ite_eq_right hc
        have h1 : |logit β v ω.val k - (if k = s then 1 else 0)| ≤ 1 := by
          have hlo := logit_nonneg β v ω.val k
          have hhi := logit_le_one β v ω.val k
          split <;> apply abs_le.mpr <;> constructor <;> linarith
        rw [hq, sub_zero, abs_of_nonneg (hw ω)]
        exact (mul_le_of_le_one_right (hw ω) h1).trans
          (le_add_of_nonneg_left (mul_nonneg (hw ω) hne))
    _ = n * E + ∑ ω ∈ D, |w ω - q ω| := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        show ∑ ω ∈ D, w ω = 1 from sum_conditionalWeight T β v s, one_mul]
    _ ≤ n * E + B * E := add_le_add le_rfl hW
    _ = _ := (add_mul n B E).symm

/-- An arbitrary subrow is exponentially small if the row is winning or all
selected columns are losing. For a losing row the weight premise is vacuous. -/
theorem IsStrictSelector.tied_subrow_bound (ha : IsStrictSelector T.support u a)
    (hg : ∀ i j, u i < u j → η ≤ v j - v i) (hB : 0 ≤ B)
    (β : Sensitivity) (s : S)
    (hW : s ∈ WinningClasses a → (∑ ω ∈ menusFor T.support s,
      |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) ≤
        B * Real.exp (-((β : ℝ) * η)))
    (I : Finset S) (hI : ∀ k ∈ I, s ∈ WinningClasses a ∨ k ∉ WinningClasses a) :
    (∑ k ∈ I, |fderiv ℝ (assessment T β) v (Pi.single k 1) s|) ≤
      ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + B) * (payoffMax T s - payoffMin T s)) *
        (β : ℝ) * Real.exp (-((β : ℝ) * η)) := by
  let := T.support.nonempty_class
  let n : ℝ := Fintype.card S
  let E := Real.exp (-((β : ℝ) * η))
  let R := payoffMax T s - payoffMin T s
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := S)
  have hR : 0 ≤ R := sub_nonneg.mpr (payoffMin_le_max T s)
  have hconst : 0 ≤ (β : ℝ) * (((n + B) * E) * R) :=
    mul_nonneg β.coe_nonneg
      (mul_nonneg (mul_nonneg (add_nonneg (zero_le_one.trans hn) hB) hE) hR)
  calc
    _ ≤ ∑ _ ∈ I, (β : ℝ) * (((n + B) * E) * R) := by
      apply Finset.sum_le_sum
      intro k hk
      rcases hI k hk with hs | hl
      · exact centered_partial_bound T β v s k _ (winner_logit_bound ha hg β hs k (hW hs))
      · apply centered_partial_bound T β v s k 0
        calc
          _ ≤ ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω * E := by
            apply Finset.sum_le_sum
            intro ω _
            rw [sub_zero, abs_of_nonneg (logit_nonneg _ _ _ _)]
            exact mul_le_mul_of_nonneg_left
              (ha.logit_loser_le hg β ω k (fun h => hl ⟨ω, h.symm⟩))
              (conditionalWeight_nonneg T β v s ω)
          _ = E := by rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]
          _ ≤ _ := le_mul_of_one_le_left hE (hn.trans (le_add_of_nonneg_right hB))
    _ ≤ ∑ _ : S, (β : ℝ) * (((n + B) * E) * R) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => hconst
    _ = _ := by simp [n, E, R]; ring

end CQL
