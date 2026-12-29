module

public import CQL.Equilibrium.SingletonUnequalGap
public import CQL.Equilibrium.SingletonPositiveLimits

/-! A zero limit probability implies a gap for unequal singleton masses in D.14.
Cross-multiplied odds also apply at zero entries of the limiting distribution. -/
@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

private theorem enlarge_identity (full : FullMonotone T) (β : Sensitivity) (u : Valuation S)
    (ν ω : Menu T.support) {i j : S} (hi : i ∈ ν.val) (hj : j ∈ ν.val) (hi' : i ∈ ω.val) (hj' : j ∉ ω.val) :
    logit β u (addClass T full ω j).val j * logit β u ν.val i =
      (1-logit β u (addClass T full ω j).val j) * logit β u ω.val i * logit β u ν.val j := by
  rw [logit_of_mem β u (show j ∈ (addClass T full ω j).val from mem_insert_self _ _),
    logit_of_mem β u hi,logit_of_mem β u hi',logit_of_mem β u hj]
  have den : logitDenom β u (addClass T full ω j).val = Real.exp ((β:ℝ)*u j) + logitDenom β u ω.val := by
    exact sum_insert hj'
  rw [den]
  field_simp [(denom_pos β u (T.support.menu_ne ω.val ω.property)).ne',
    (denom_pos β u (T.support.menu_ne ν.val ν.property)).ne',
    (add_pos (Real.exp_pos ((β:ℝ)*u j)) (denom_pos β u (T.support.menu_ne ω.val ω.property))).ne']
  ring

/-- A zero available entry forces another label to win each enlargement,
even when singleton masses differ. Cross products pass to the actual profile limit. -/
theorem mass_gap_of_zero_limit (h : Assumptions T) (full : FullMonotone T)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} {q : ChoiceProfile T.support}
    (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q))
    (ν : Menu T.support) (i : S) (hi : i ∈ ν.val) (qi : q.val ν i = 0) :
    ∃ j, mass0 T {j}+selectionMass T q i ≤ selectionMass T q j := by
  have available (ω : Menu T.support) (hp : 0 < q.val ω i) : i ∈ ω.val := by
    by_contra hn
    exact hp.ne' (q.of_notMem ω hn)
  have ex : ∃ j ∈ ν.val, 0 < q.val ν j := by
    by_contra! hn
    have zero := sum_eq_zero fun j (hj : j ∈ ν.val) => le_antisymm (hn j hj) (q.nonneg ν j)
    rw [q.sum_row ν] at zero
    norm_num at zero
  obtain ⟨j,hj,hpos⟩ := ex
  have lim (ω : Menu T.support) (s : S) : Tendsto (fun n => logit (b n) (u n) ω.val s) atTop (𝓝 (q.val ω s)) :=
    ((continuous_choiceProfile_entry ω s).tendsto q).comp hq
  have exclude (ω : Menu T.support) (hp : 0 < q.val ω i) : j ∉ ω.val := by
    intro hj'
    have hi' := available ω hp
    have cross := tendsto_nhds_unique_of_forall ((lim ν i).mul (lim ω j)) ((lim ν j).mul (lim ω i))
      (fun n => logit_cross_products T (b n) (u n) ν ω hi hj hi' hj')
    rw [qi,zero_mul] at cross
    exact (mul_pos hpos hp).ne' cross.symm
  have wins (ω : Menu T.support) (hp : 0 < q.val ω i) : q.val (addClass T full ω j) j = 1 := by
    let ω' := addClass T full ω j
    have lim' := lim ω' j
    have hi' := available ω hp
    have l := tendsto_nhds_unique_of_forall (lim'.mul (lim ν i))
      (((tendsto_const_nhds (x := (1:ℝ))).sub lim').mul (lim ω i) |>.mul (lim ν j))
      (fun n => enlarge_identity T full (b n) (u n) ν ω hi hj hi' (exclude ω hp))
    rw [qi,mul_zero] at l
    have z₁ := (mul_eq_zero.mp l.symm).resolve_right hpos.ne'
    have z₂ := (mul_eq_zero.mp z₁).resolve_right hp.ne'
    exact (sub_eq_zero.mp z₂).symm
  exact ⟨j,mass_gap_unequal T h full q i j exclude wins⟩

end CQL.HighSingleton
