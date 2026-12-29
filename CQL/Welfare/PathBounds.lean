module

public import CQL.Welfare.BinaryRule
public import CQL.Welfare.EfficientGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Choice errors and welfare along an efficient path

Appendix F, Lemma F.3 and Proposition F.4 (PDF pp. 98–99).
-/

@[expose] public section

noncomputable section

namespace CQL.CommonMonotoneBinaryRule

/-- The probability for the two endpoints is bounded by the sum of the two edge errors. -/
theorem prob_le_two_edges (Q : CommonMonotoneBinaryRule) (a b c : ℝ) :
    Q.prob (c, a) ≤ Q.prob (b, a) + Q.prob (c, b) := by
  by_cases hcb : c ≤ b
  · exact (Q.mono_first a hcb).trans (le_add_of_nonneg_right (Q.bounds c b).1)
  by_cases hba : b ≤ a
  · exact (Q.anti_second c hba).trans (le_add_of_nonneg_left (Q.bounds b a).1)
  have h₁ := Q.mono_first a (le_of_not_ge hba)
  have h₂ := Q.mono_first b (le_of_not_ge hcb)
  change Q.prob (a, a) ≤ Q.prob (b, a) at h₁
  change Q.prob (b, b) ≤ Q.prob (c, b) at h₂
  linarith [(Q.bounds c a).2, Q.tie a, Q.tie b]

private theorem prob_le_path_sum (Q : CommonMonotoneBinaryRule) (n : ℕ)
    (a : Fin (n + 2) → ℝ) :
    Q.prob (a (Fin.last (n + 1)), a 0) ≤ ∑ i : Fin (n + 1), Q.prob (a i.succ, a i.castSucc) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (Q.prob_le_two_edges _ _ _).trans
      (add_le_add (ih fun i => a i.castSucc) le_rfl)

/-- Lemma F.3 (F.6), including equal endpoints and arbitrary intermediate scores. -/
theorem one_le_path_sum (Q : CommonMonotoneBinaryRule) (d : ℕ) (hd : 2 ≤ d)
    (a : Fin (d + 1) → ℝ) (ha : a 0 ≤ a (Fin.last d)) :
    1 ≤ ∑ i : Fin d, Q.prob (a i.succ, a i.castSucc) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [Fin.sum_univ_castSucc]
  let b := a (Fin.last (n + 1)).castSucc
  exact (Q.complementary b (a 0)).symm.le.trans
    (add_le_add (prob_le_path_sum Q n fun i => a i.castSucc) (Q.mono_first b ha))

end CQL.CommonMonotoneBinaryRule

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A path of distinct classes together with any choice of supported comparison witnesses. -/
structure EfficientPath {H : MenuSupport S} (b : Selector H) (d : ℕ) where
  node : Fin (d + 1) → S
  menu : Fin d → Menu H
  distinct : Function.Injective node
  wins : ∀ i, (b (menu i)).val = node i.castSucc
  rival : ∀ i, node i.succ ∈ (menu i).val

/-- Equation (F.7) uses the highest payoff over *all* available rivals. -/
def runnerUpGap (T : ReducedTree S) (b : Selector T.support) (ω : Menu T.support) : ℝ :=
  payoff0 T ω.val (b ω).val - sSup (payoff0 T ω.val '' (↑(ω.val.erase (b ω).val) : Set S))

theorem runnerUpGap_pos {T : ReducedTree S} {b : Selector T.support} (hb : UniqueBest T b)
    (ω : Menu T.support) (hr : (ω.val.erase (b ω).val).Nonempty) : 0 < runnerUpGap T b ω := by
  apply sub_pos.mpr
  apply (((ω.val.erase (b ω).val).finite_toSet.image _).csSup_lt_iff (hr.to_set.image _)).2
  rintro _ ⟨r, hr, rfl⟩
  exact hb ω r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1

/-- A menu's expected shortfall pays its runner-up gap for every unit of mass away from the winner. -/
theorem runnerUpGap_mul_failure_le_menuShortfall {T : ReducedTree S} {b : Selector T.support}
    (hb : UniqueBest T b) (q : ChoiceProfile T.support) (ω : Menu T.support) :
    runnerUpGap T b ω * (1 - q.val ω (b ω).val) ≤ menuShortfall T q ω := by
  let w := (b ω).val
  have hw : w ∈ ω.val := (b ω).property
  have hsum : ∑ r ∈ ω.val.erase w, q.val ω r = 1 - q.val ω w :=
    eq_sub_iff_add_eq.mpr ((ω.val.sum_erase_add _ hw).trans (q.sum_row ω))
  change runnerUpGap T b ω * (1 - q.val ω w) ≤ _
  rw [← hsum, Finset.mul_sum]
  calc
    _ ≤ ∑ r ∈ ω.val.erase w, q.val ω r * (menuMax T.support (payoff0 T ω.val) ω - payoff0 T ω.val r) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [mul_comm (runnerUpGap T b ω), hb.menuMax_eq]
      apply mul_le_mul_of_nonneg_left _ (q.nonneg ω r)
      exact sub_le_sub_left (le_csSup ((ω.val.erase w).finite_toSet.image _).bddAbove ⟨r, hr, rfl⟩) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun r hr _ => mul_nonneg (q.nonneg ω r) (sub_nonneg.mpr (le_menuMax _ _ _ hr))

namespace EfficientPath

section Witnesses

variable {H : MenuSupport S} {b : Selector H} {d : ℕ} (P : EfficientPath b d)

theorem adjacent_ne (i : Fin d) : P.node i.castSucc ≠ P.node i.succ :=
  fun h => (Fin.ne_of_lt i.castSucc_lt_succ) (P.distinct h)

theorem winner_mem (i : Fin d) : P.node i.castSucc ∈ (P.menu i).val :=
  P.wins i ▸ (b (P.menu i)).property

theorem rival_mem_erase (i : Fin d) : P.node i.succ ∈ (P.menu i).val.erase (b (P.menu i)).val := by
  rw [P.wins]
  exact Finset.mem_erase.mpr ⟨(P.adjacent_ne i).symm, P.rival i⟩

theorem edge (i : Fin d) : EfficientEdge b (P.node i.castSucc) (P.node i.succ) :=
  ⟨P.menu i, P.wins i, P.rival i, (P.adjacent_ne i).symm⟩

/-- A menu cannot witness two different edges, since it prescribes one winning class. -/
theorem menu_injective : Function.Injective P.menu := by
  intro i j h
  apply Fin.ext
  have he : i.castSucc = j.castSucc := P.distinct <|
    (P.wins i).symm.trans ((congrArg (fun ω => (b ω).val) h).trans (P.wins j))
  exact congrArg (fun k : Fin (d + 1) => k.val) he

/-- Probability of missing the efficient class on the indicated witness. -/
def failure (q : ChoiceProfile H) (i : Fin d) : ℝ := 1 - q.val (P.menu i) (P.node i.castSucc)

theorem failure_nonneg (q : ChoiceProfile H) (i : Fin d) : 0 ≤ P.failure q i :=
  sub_nonneg.mpr (q.le_one _ _)

/-- If the witness has two classes, its entire failure probability belongs to the rival. -/
theorem failure_eq_rival_of_binary (q : ChoiceProfile H) (i : Fin d)
    (hpair : (P.menu i).val = {P.node i.castSucc, P.node i.succ}) :
    P.failure q i = q.val (P.menu i) (P.node i.succ) := by
  have h := q.sum_row (P.menu i)
  rw [hpair] at h
  simp [P.adjacent_ne i] at h
  exact sub_eq_of_eq_add (h.symm.trans (add_comm _ _))

/-- Comparison with the two-class logit bounds the winner's probability in its full menu. -/
theorem binaryLogit_le_failure (β : Sensitivity) (v : Valuation S) (i : Fin d) :
    (CommonMonotoneBinaryRule.logitRule β).prob (v (P.node i.succ), v (P.node i.castSucc)) ≤
      P.failure (logitProfile H β v) i := by
  let w := P.node i.castSucc
  let r := P.node i.succ
  let f (s : S) := Real.exp (β * v s)
  have hwr : w ≠ r := P.adjacent_ne i
  have hpair : ({w, r} : Finset S) ⊆ (P.menu i).val := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨P.winner_mem i, P.rival i⟩
  have hden : f w + f r ≤ logitDenom β v (P.menu i).val := by
    calc
      _ = ∑ s ∈ ({w, r} : Finset S), f s := by simp [hwr]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair fun s _ _ => (Real.exp_pos _).le
  let Q := CommonMonotoneBinaryRule.logitRule β
  have hwin : f w / logitDenom β v (P.menu i).val ≤ Q.prob (v w, v r) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (add_pos (Real.exp_pos _) (Real.exp_pos _)) hden
  change Q.prob (v r, v w) ≤ 1 - logit β v (P.menu i).val w
  rw [logit_of_mem β v (P.winner_mem i)]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hwin).trans_eq (Q.complementary (v r) (v w)))

/-- Common-score logits accumulate at least one unit of failure across all the full witness rows. -/
theorem one_le_sum_failure_logit (hd : 2 ≤ d) (β : Sensitivity) (v : Valuation S)
    (hv : v (P.node 0) ≤ v (P.node (Fin.last d))) :
    1 ≤ ∑ i, P.failure (logitProfile H β v) i :=
  ((CommonMonotoneBinaryRule.logitRule β).one_le_path_sum d hd (v ∘ P.node) hv).trans
    (Finset.sum_le_sum fun i _ => P.binaryLogit_le_failure β v i)

/-- The lower bound on errors needs a common rule only on the chosen binary witnesses. -/
theorem one_le_sum_failure_binary (hd : 2 ≤ d) (Q : CommonMonotoneBinaryRule) (v : Valuation S)
    (q : ChoiceProfile H) (hv : v (P.node 0) ≤ v (P.node (Fin.last d)))
    (hbinary : ∀ i, (P.menu i).val = {P.node i.castSucc, P.node i.succ} ∧
      q.val (P.menu i) (P.node i.succ) = Q.prob (v (P.node i.succ), v (P.node i.castSucc))) :
    1 ≤ ∑ i, P.failure q i :=
  (Q.one_le_path_sum d hd (v ∘ P.node) hv).trans_eq (Finset.sum_congr rfl fun i _ =>
    ((P.failure_eq_rival_of_binary q i (hbinary i).1).trans (hbinary i).2).symm)

end Witnesses

section Welfare

variable (T : ReducedTree S) {b : Selector T.support} {d : ℕ} (P : EfficientPath b d)

/-- The selected witness's mass times its winner-to-runner-up payoff difference. -/
def weightedGap (i : Fin d) : ℝ := T.parameters.mass (P.menu i) * runnerUpGap T b (P.menu i)

/-- Equation (F.7). `cost_isLeast` identifies this infimum with an attained finite minimum. -/
def cost : ℝ := sInf (Set.range (P.weightedGap T))

theorem cost_isLeast (hd : 0 < d) : IsLeast (Set.range (P.weightedGap T)) (P.cost T) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (Set.range_nonempty _).isLeast_csInf (Set.finite_range _)

theorem weightedGap_pos (hb : UniqueBest T b) (i : Fin d) : 0 < P.weightedGap T i :=
  mul_pos (T.parameters.mass_pos _) (runnerUpGap_pos hb _ ⟨_, P.rival_mem_erase i⟩)

theorem cost_pos (hb : UniqueBest T b) (hd : 0 < d) : 0 < P.cost T := by
  obtain ⟨i, hi⟩ := (P.cost_isLeast T hd).1
  exact hi ▸ P.weightedGap_pos T hb i

/-- Replacing every weighted witness gap by its minimum preserves the lower bound. -/
theorem cost_mul_sum_failure_le (q : ChoiceProfile T.support) :
    P.cost T * (∑ i, P.failure q i) ≤ ∑ i, P.weightedGap T i * P.failure q i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) (P.failure_nonneg q i)

/-- Each distinct witness contributes its weighted gap times its own failure probability. -/
theorem sum_weightedGap_mul_failure_le (hb : UniqueBest T b) (q : ChoiceProfile T.support) :
    (∑ i, P.weightedGap T i * P.failure q i) ≤ menuWelfare T - welfare T q := by
  let lossMass (ω : Menu T.support) := T.parameters.mass ω * menuShortfall T q ω
  calc
    _ ≤ ∑ i, lossMass (P.menu i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [weightedGap, mul_assoc, failure, ← P.wins]
      exact mul_le_mul_of_nonneg_left (runnerUpGap_mul_failure_le_menuShortfall hb q _) (T.parameters.mass_pos _).le
    _ = ∑ ω ∈ Finset.univ.image P.menu, lossMass ω := (Finset.sum_image P.menu_injective.injOn).symm
    _ ≤ ∑ ω, lossMass ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun ω _ _ => mul_nonneg (T.parameters.mass_pos _).le (menuShortfall_nonneg _ _ _)
    _ = _ := (menuWelfare_sub_welfare T q).symm

/-- The menu benchmark bound applies to any feasible policy with total witness failure at least one. -/
theorem welfare_le_menuWelfare_sub_cost (hb : UniqueBest T b) (hd : 0 < d)
    (q : ChoiceProfile T.support) (hfailure : 1 ≤ ∑ i, P.failure q i) : welfare T q ≤ menuWelfare T - P.cost T := by
  have h : P.cost T ≤ menuWelfare T - welfare T q := calc
    _ = P.cost T * 1 := (mul_one _).symm
    _ ≤ P.cost T * (∑ i, P.failure q i) := mul_le_mul_of_nonneg_left hfailure (P.cost_pos T hb hd).le
    _ ≤ _ := (P.cost_mul_sum_failure_le T q).trans (P.sum_weightedGap_mul_failure_le T hb q)
  linarith only [h]

/-- Proposition F.4, first clause (F.8). The full logit row may have any number of classes. -/
theorem welfare_logit_le_coarseWelfare_sub_cost (hb : UniqueBest T b)
    (hacyc : ComparisonAcyclic (EfficientEdge b)) (hd : 2 ≤ d) (β : Sensitivity) (v : Valuation S)
    (hv : v (P.node 0) ≤ v (P.node (Fin.last d))) :
    welfare T (logitProfile T.support β v) ≤ coarseWelfare T - P.cost T := by
  rw [coarseWelfare_eq_menuWelfare_of_acyclic hb hacyc]
  apply P.welfare_le_menuWelfare_sub_cost T hb (by omega)
  exact P.one_le_sum_failure_logit hd β v hv

/-- Proposition F.4, binary-witness clause. Rows outside the chosen witnesses are unrestricted. -/
theorem welfare_binary_le_coarseWelfare_sub_cost (hb : UniqueBest T b)
    (hacyc : ComparisonAcyclic (EfficientEdge b)) (hd : 2 ≤ d)
    (Q : CommonMonotoneBinaryRule) (v : Valuation S) (q : ChoiceProfile T.support)
    (hv : v (P.node 0) ≤ v (P.node (Fin.last d)))
    (hbinary : ∀ i, (P.menu i).val = {P.node i.castSucc, P.node i.succ} ∧
      q.val (P.menu i) (P.node i.succ) = Q.prob (v (P.node i.succ), v (P.node i.castSucc))) :
    welfare T q ≤ coarseWelfare T - P.cost T := by
  rw [coarseWelfare_eq_menuWelfare_of_acyclic hb hacyc]
  apply P.welfare_le_menuWelfare_sub_cost T hb (by omega)
  exact P.one_le_sum_failure_binary hd Q v q hv hbinary

end Welfare
end EfficientPath
end CQL
