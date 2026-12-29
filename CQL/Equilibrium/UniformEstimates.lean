module

public import CQL.Equilibrium.UniformConditionalWeights
public import CQL.Equilibrium.Derivatives

/-! Uniform conditional-weight, assessment and induced row-sum estimates of Lemma B.5,
Appendix pp. 60–61. A common ambient ball, rate and prefactor work for all coordinates. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {u v : Valuation S}
  {a : Selector T.support}

theorem closestAssessment_eq_weightedSum (T : ReducedTree S) (u : Valuation S) (s : S) :
    closestAssessment T u s =
      ∑ ω ∈ menusFor T.support s, closestMenuWeight T u s ω * payoff0 T ω.val s := by
  have row (ω : Menu T.support) :
      closestMenuWeight T u s ω * payoff0 T ω.val s =
        if ω ∈ closestMenus T u s then (T.parameters.mass ω * payoff0 T ω.val s) / closestMass T u s else 0 := by
    by_cases hm : ω ∈ closestMenus T u s
    · simp [closestMenuWeight, hm]; ring
    · simp [closestMenuWeight, hm]
  simp_rw [row]
  rw [sum_on_closestMenus, ← Finset.sum_div]
  rfl

private theorem assessment_weight_error (T : ReducedTree S) (β : Sensitivity)
    (v u : Valuation S) (s : S) {M : ℝ}
    (hm : ∀ ω ∈ menusFor T.support s, |payoff0 T ω.val s| ≤ M) :
    |assessment T β v s - closestAssessment T u s| ≤
      (∑ ω ∈ menusFor T.support s, |conditionalWeight T β v s ω - closestMenuWeight T u s ω|)*M := by
  rw [assessment_eq_weightedSum, closestAssessment_eq_weightedSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω hw => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hm ω hw) (abs_nonneg _)

private theorem derivative_row_error (ha : IsStrictSelector T.support u a)
    {η C M : ℝ} (hg : ∀ i j, u i < u j → η ≤ v j - v i) (hm0 : 0 ≤ M)
    (β : Sensitivity) (s t : S)
    (hc : ∀ ω ∈ menusFor T.support s, ω ∈ closestMenus T u s ↔ (a ω).val = t)
    (hp : ∀ ω ∈ menusFor T.support s, |payoff0 T ω.val s - assessment T β v s| ≤ M)
    (hW : ∑ ω ∈ menusFor T.support s, |conditionalWeight T β v s ω - closestMenuWeight T u s ω| ≤
      C * Real.exp (-((β:ℝ)*η))) :
    ∑ k : S, |fderiv ℝ (assessment T β) v (Pi.single k 1) s| ≤
      ((Fintype.card S : ℝ)*((Fintype.card S : ℝ)+C)*M) * β * Real.exp (-((β:ℝ)*η)) := by
  let n : ℝ := Fintype.card S
  let E := Real.exp (-((β:ℝ)*η))
  let w := conditionalWeight T β v s
  let q := closestMenuWeight T u s
  let G := menusFor T.support s
  have hw (ω : Menu T.support) : 0 ≤ w ω := conditionalWeight_nonneg T β v s ω
  have hne : 0 ≤ n*E := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have row (k : S) : |fderiv ℝ (assessment T β) v (Pi.single k 1) s| ≤
      (β:ℝ) * ((n+C)*E*M) := by
    let c : ℝ := if k = t then 1 else 0
    have err (ω : Menu T.support) (hω : ω ∈ G) :
        w ω * |logit β v ω.val k - c| ≤ w ω * (n*E) + |w ω - q ω| := by
      by_cases h : ω ∈ closestMenus T u s
      · have he := ha.logit_winner_error hg β ω k
        rw [(hc ω hω).1 h] at he
        exact (mul_le_mul_of_nonneg_left he (hw ω)).trans (le_add_of_nonneg_right (abs_nonneg _))
      · have hq : q ω = 0 := ite_eq_right h
        have hb : |logit β v ω.val k - c| ≤ 1 := by
          have h₀ := logit_nonneg β v ω.val k
          have h₁ := logit_le_one β v ω.val k
          dsimp [c]
          split <;> apply abs_le.mpr <;> constructor <;> linarith
        rw [hq, sub_zero, abs_of_nonneg (hw ω)]
        exact (mul_le_of_le_one_right (hw ω) hb).trans (le_add_of_nonneg_left (mul_nonneg (hw ω) hne))
    have weight : ∑ ω ∈ G, w ω * |logit β v ω.val k - c| ≤ (n+C)*E := calc
      _ ≤ ∑ ω ∈ G, (w ω * (n*E) + |w ω - q ω|) := Finset.sum_le_sum err
      _ = n*E + ∑ ω ∈ G, |w ω-q ω| := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ ω ∈ G, w ω = 1 from sum_conditionalWeight T β v s, one_mul]
      _ ≤ n*E + C*E := add_le_add le_rfl hW
      _ = _ := by ring
    rw [assessment_partial_eq_centered_sub T β v s k c, abs_mul, abs_neg, abs_of_nonneg β.coe_nonneg]
    apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ ω ∈ G, (w ω * |logit β v ω.val k - c|)*M := by
        apply Finset.sum_le_sum
        intro ω hω
        rw [abs_mul, abs_mul, abs_of_nonneg (hw ω)]
        exact mul_le_mul_of_nonneg_left (hp ω hω) (mul_nonneg (hw _) (abs_nonneg _))
      _ = (∑ ω ∈ G, w ω * |logit β v ω.val k - c|)*M := Finset.sum_mul _ _ _ |>.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right weight hm0
  calc
    _ ≤ ∑ _k : S, (β:ℝ)*((n+C)*E*M) := Finset.sum_le_sum fun k _ => row k
    _ = _ := by simp [n, E]; ring

/-- B.5, equations (B.9)–(B.11), in the ambient sup norm. Strict winners can tie
across unrelated menus. The derivative estimate bounds every absolute row sum and
hence the induced maximum-row-sum norm. -/
theorem IsStrictSelector.uniform_estimates (ha : IsStrictSelector T.support u a)
    (hu : HasUniqueClosestWinner T.support u a) :
    ∃ r η C : ℝ, 0 < r ∧ 0 < η ∧ 0 < C ∧
      ∀ (β : Sensitivity), 1 ≤ β → ∀ v ∈ Metric.closedBall u r,
        (∀ s : S, (∑ ω ∈ menusFor T.support s,
          |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) ≤ C * Real.exp (-((β:ℝ)*η))) ∧
        ‖assessment T β v - closestAssessment T u‖ ≤ C * Real.exp (-((β:ℝ)*η)) ∧
        ∀ s : S, (∑ k : S, |fderiv ℝ (assessment T β) v (Pi.single k 1) s|) ≤
          C * (β:ℝ) * Real.exp (-((β:ℝ)*η)) := by
  obtain ⟨r, η, B, hr, hη, hB, hbounds⟩ := ha.uniform_conditionalWeights hu
  obtain ⟨t, ht⟩ := ha.exists_closestWinner hu
  let n : ℝ := Fintype.card S
  let M := 1 + ‖payoffMin T‖ + ‖payoffMax T‖
  have hm : 0 ≤ M := by dsimp [M]; positivity
  have inside (s : S) (x : ℝ) (hl : payoffMin T s ≤ x) (hh : x ≤ payoffMax T s) : |x| ≤ M := by
    have h1 : |payoffMin T s| ≤ ‖payoffMin T‖ := norm_le_pi_norm (payoffMin T) s
    have h2 : |payoffMax T s| ≤ ‖payoffMax T‖ := norm_le_pi_norm (payoffMax T) s
    dsimp [M]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, norm_nonneg (payoffMax T)],
      by linarith [(abs_le.mp h2).2, norm_nonneg (payoffMin T)]⟩
  let C := max B (max (B*M) (n*(n+B)*(2*M)))
  have hWC : B ≤ C := le_max_left _ _
  have hGC : B*M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : n*(n+B)*(2*M) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r, η, C, hr, hη, hB.trans_le hWC, fun β _ v hv => ?_⟩
  let E := Real.exp (-((β:ℝ)*η))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have weights := (hbounds v hv).2 β
  have pay (s : S) (ω : Menu T.support) (hw : ω ∈ menusFor T.support s) :
      |payoff0 T ω.val s| ≤ M := inside s _ (payoffMin_le T s hw) (le_payoffMax T s hw)
  refine ⟨fun s => (weights s).trans (mul_le_mul_of_nonneg_right hWC he),
    (pi_norm_le_iff_of_nonneg (mul_nonneg (hB.le.trans hWC) he)).mpr (fun s => ?_), fun s => ?_⟩
  · have h := (assessment_weight_error T β v u s (pay s)).trans (mul_le_mul_of_nonneg_right (weights s) hm)
    change |assessment T β v s-closestAssessment T u s| ≤ C*E
    exact h.trans (by calc
      (B*E)*M = (B*M)*E := by ring
      _ ≤ C*E := mul_le_mul_of_nonneg_right hGC he)
  · have hval := assessment_mem_payoffBox T β v
    have hdiff (ω : Menu T.support) (hw : ω ∈ menusFor T.support s) :
        |payoff0 T ω.val s - assessment T β v s| ≤ 2*M :=
      (abs_sub _ _).trans (by linarith [pay s ω hw, inside s _ (hval.1 s) (hval.2 s)])
    exact (derivative_row_error ha (hbounds v hv).1 (by linarith : 0 ≤ 2*M) β s (t s)
      (ht s).2.1 hdiff (weights s)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDC β.coe_nonneg) he)

end CQL
