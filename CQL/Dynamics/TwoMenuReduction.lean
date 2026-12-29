module

public import CQL.Dynamics.TwoMenuScalar
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Ring

/-! December 24, Appendix C.6, lines 3982–4018, physical p. 77.
Reduction on any set on which every globally constant target has
already fixed its valuation coordinate. -/

@[expose] public section
noncomputable section

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (U : Set (Valuation S))

private theorem constant_of_unique_menu (i : S)
    (hu : ∀ l r : Menu T.support, i ∈ l.val → i ∈ r.val → l = r) :
    ∃ d : ℝ, ∀ v, assessment T β v i = d := by
  obtain ⟨w, hw⟩ := menusFor_nonempty T.support i
  have he : menusFor T.support i = {w} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hw, fun l hl => hu l w (mem_menusFor.mp hl) (mem_menusFor.mp hw)⟩
  refine ⟨payoff0 T w.val i, fun v => ?_⟩
  have hw1 := sum_conditionalWeight T β v i
  rw [he, Finset.sum_singleton] at hw1
  rw [assessment_eq_weightedSum, he, Finset.sum_singleton, hw1, one_mul]

private def outsideSum (I : Finset S) (w : Menu T.support) : ℝ :=
  logitDenom β (assessment T β 0) (w.val \ I)

private theorem outsideSum_nonneg (I : Finset S) (w : Menu T.support) :
    0 ≤ outsideSum T β I w :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private theorem ordered_two_menu_case (hβ : 0 < (β : ℝ)) (I : Finset S) (hne : I.Nonempty)
    (out : ∀ i ∉ I, ∃ d : ℝ, ∀ v, assessment T β v i = d)
    (fixes : ∀ i d, (∀ v, assessment T β v i = d) → ∀ v ∈ U, v i = d)
    (m n : Menu T.support) (hmn : m ≠ n) (cover : ∀ l : Menu T.support, l = m ∨ l = n)
    (hm : I ⊆ m.val) (hn : I ⊆ n.val) (horder : outsideSum T β I n ≤ outsideSum T β I m) :
    (∀ i, ∃ d : ℝ, ∀ v ∈ U, assessment T β v i = d) ∨ Nonempty (TwoMenuForm T β U) := by
  let W : TwoMenuWeights :=
    ⟨T.parameters.mass m, T.parameters.mass n, outsideSum T β I m, outsideSum T β I n,
      T.parameters.mass_pos m, T.parameters.mass_pos n,
      outsideSum_nonneg T β I m, outsideSum_nonneg T β I n⟩
  let a := payoff0 T n.val
  let b := fun i => payoff0 T m.val i - a i
  have hmenus (i : S) (hi : i ∈ I) : menusFor T.support i = {m, n} := by
    ext w
    rw [mem_menusFor, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ => cover w, fun h => h.elim (fun e => e.symm ▸ hm hi) (fun e => e.symm ▸ hn hi)⟩
  have hd (v : Valuation S) (hv : v ∈ U) (w : Menu T.support) (hw : I ⊆ w.val) :
      logitDenom β v w.val = logitDenom β v I + outsideSum T β I w := by
    unfold outsideSum logitDenom
    rw [← Finset.sum_sdiff hw, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨d, hc⟩ := out i (Finset.mem_sdiff.mp hi).2
    rw [fixes i d hc v hv, hc 0]
  have rates (v : Valuation S) (hv : v ∈ U) (i : S) (hi : i ∈ I) :
      propensity T β v i = Real.exp ((β:ℝ)*v i) * W.H (logitDenom β v I) := by
    change (∑ w ∈ menusFor T.support i, T.parameters.mass w * logit β v w.val i) = _
    rw [hmenus i hi, Finset.sum_pair hmn, logit_of_mem _ _ (hm hi), logit_of_mem _ _ (hn hi),
      hd v hv m hm, hd v hv n hn]
    dsimp only [W, TwoMenuWeights.H]
    ring
  have targets (v : Valuation S) (hv : v ∈ U) (i : S) (hi : i ∈ I) :
      assessment T β v i = a i + b i * W.Q (logitDenom β v I) := by
    have hw : conditionalWeight T β v i m = W.Q (logitDenom β v I) := by
      rw [conditionalWeight, logit_of_mem _ _ (hm hi), hd v hv m hm, rates v hv i hi,
        W.Q_eq (denom_pos β v hne), ← mul_div_assoc, mul_comm (T.parameters.mass m),
        mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    have hw' := sum_conditionalWeight T β v i
    rw [hmenus i hi, Finset.sum_pair hmn, hw] at hw'
    rw [assessment_eq_weightedSum, hmenus i hi, Finset.sum_pair hmn, hw,
      show conditionalWeight T β v i n = _ from eq_sub_of_add_eq' hw']
    dsimp only [b, a]
    ring
  have outside (i : S) (hi : i ∉ I) : ∃ d : ℝ, ∀ v ∈ U, assessment T β v i = d := by
    obtain ⟨d, hc⟩ := out i hi
    exact ⟨d, fun v _ => hc v⟩
  rcases horder.eq_or_lt with he | hlt
  · left
    intro i
    by_cases hi : i ∈ I
    · refine ⟨a i + b i * (W.p / (W.p + W.q)), fun v hv => ?_⟩
      rw [targets v hv i hi, W.Q_constant he (denom_pos β v hne)]
    · exact outside i hi
  · exact Or.inr ⟨⟨I, hne, a, b, W.H, W.Q, hβ, W.Hpos, W.Hcont, W.Qmono hlt,
      W.Qsmooth, outside, rates, targets,
      (W.finite_fixedPoints I hne a b β).countable.dense_compl ℝ⟩⟩

/-- Two supported menus suffice for the common scalar representation.
The alternative covers constant targets, including the zero sensitivity,
single-menu, disjoint-menu and equal outside-sum cases. -/
theorem twoMenuForm_or_constant (h : T.support.menus.card ≤ 2)
    (fixes : ∀ i d, (∀ v, assessment T β v i = d) → ∀ v ∈ U, v i = d) :
    (∀ i, ∃ d : ℝ, ∀ v ∈ U, assessment T β v i = d) ∨ Nonempty (TwoMenuForm T β U) := by
  by_cases hzero : β = 0
  · subst β
    exact Or.inl fun i => ⟨assessment T 0 0 i, fun v _ =>
      (assessment_zero T v i).trans (assessment_zero T 0 i).symm⟩
  have hβ : 0 < (β : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hzero)
  have hc : (Finset.univ : Finset (Menu T.support)).card ≤ 2 := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact h
  rcases hc.eq_or_lt with he | hlt
  · obtain ⟨m, n, hmn, he⟩ := Finset.card_eq_two.mp he
    have cover (w : Menu T.support) : w = m ∨ w = n := by
      have hw := Finset.mem_univ w
      rwa [he, Finset.mem_insert, Finset.mem_singleton] at hw
    let I := m.val ∩ n.val
    have out (i : S) (hi : i ∉ I) : ∃ d : ℝ, ∀ v, assessment T β v i = d := by
      apply constant_of_unique_menu
      intro l r hl hr
      rcases cover l with rfl | rfl <;> rcases cover r with rfl | rfl
      · rfl
      · exact (hi (Finset.mem_inter.mpr ⟨hl, hr⟩)).elim
      · exact (hi (Finset.mem_inter.mpr ⟨hr, hl⟩)).elim
      · rfl
    by_cases hne : I.Nonempty
    · rcases le_total (outsideSum T β I n) (outsideSum T β I m) with hnm | hmn'
      · exact ordered_two_menu_case T β U hβ I hne out fixes m n hmn cover
          Finset.inter_subset_left Finset.inter_subset_right hnm
      · exact ordered_two_menu_case T β U hβ I hne out fixes n m hmn.symm
          (fun w => (cover w).symm) Finset.inter_subset_right Finset.inter_subset_left hmn'
    · left
      intro i
      obtain ⟨d, hd⟩ := out i (fun hi => hne ⟨i, hi⟩)
      exact ⟨d, fun v _ => hd v⟩
  · left
    intro i
    obtain ⟨d, hd⟩ := constant_of_unique_menu T β i (fun l r _ _ =>
      Finset.card_le_one.mp (Nat.le_of_lt_succ hlt) l (Finset.mem_univ _) r (Finset.mem_univ _))
    exact ⟨d, fun v _ => hd v⟩

end CQL
