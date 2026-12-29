module

public import CQL.Equilibrium.HighSingletonTotal
public import CQL.Equilibrium.HighSingletonLimits

/-! No supported choice probability can vanish in any limiting profile for D.5.
Cross-multiplied odds also apply at zero entries of the limiting distribution. -/
@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem logit_cross_products (β : Sensitivity) (u : Valuation S) (ν ω : Menu T.support)
    {i j : S} (hi : i ∈ ν.val) (hj : j ∈ ν.val) (hi' : i ∈ ω.val) (hj' : j ∈ ω.val) :
    logit β u ν.val i * logit β u ω.val j = logit β u ν.val j * logit β u ω.val i := by
  rw [logit_of_mem β u hi,logit_of_mem β u hj,logit_of_mem β u hi',logit_of_mem β u hj']
  ring

private theorem enlarge_identity {m : ℝ} (full : MonotoneMenus T m) (β : Sensitivity) (u : Valuation S)
    (ν ω : Menu T.support) {i j : S} (hi : i ∈ ν.val) (hj : j ∈ ν.val) (hi' : i ∈ ω.val) (hj' : j ∉ ω.val) :
    logit β u (withClass T full ω j).val j * logit β u ν.val i =
      (1-logit β u (withClass T full ω j).val j) * logit β u ω.val i * logit β u ν.val j := by
  rw [logit_of_mem β u (show j ∈ (withClass T full ω j).val from mem_insert_self _ _),
    logit_of_mem β u hi,logit_of_mem β u hi',logit_of_mem β u hj]
  have den : logitDenom β u (withClass T full ω j).val = Real.exp ((β:ℝ)*u j) + logitDenom β u ω.val := by
    exact sum_insert hj'
  rw [den]
  field_simp [(denom_pos β u (T.support.menu_ne ω.val ω.property)).ne',
    (denom_pos β u (T.support.menu_ne ν.val ν.property)).ne',
    (add_pos (Real.exp_pos ((β:ℝ)*u j)) (denom_pos β u (T.support.menu_ne ω.val ω.property))).ne']
  ring

/-- D.5.p3 on every convergent joint high-sensitivity subsequence. The mass
injection is applied to an absent limiting coordinate of an actually available class. -/
theorem cluster_positive (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m) (hz : 2*magnitude T/m^2 < z)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} {v : Valuation S} {q : ChoiceProfile T.support}
    (hb : Tendsto b atTop atTop) (hs : ∀ n, IsSVE (shift T z) (b n) (u n))
    (hu : Tendsto u atTop (𝓝 v)) (hq : Tendsto (fun n => logitProfile T.support (b n) (u n)) atTop (𝓝 q)) :
    ∀ (ν : Menu T.support) (i : S), i ∈ ν.val → 0 < q.val ν i := by
  have hv := isVE_of_tendsto_logitProfile (shift T z) hb hs hu hq
  have eq := all_equal T h full hz hv
  intro ν i hi
  by_contra! hzq
  have qi : q.val ν i = 0 := le_antisymm hzq (q.nonneg ν i)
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
    have hi' := (hv.1 ω i hp).1
    have cross := tendsto_nhds_unique_of_forall ((lim ν i).mul (lim ω j)) ((lim ν j).mul (lim ω i))
      (fun n => logit_cross_products T (b n) (u n) ν ω hi hj hi' hj')
    rw [qi,zero_mul] at cross
    exact (mul_pos hpos hp).ne' cross.symm
  have wins (ω : Menu T.support) (hp : 0 < q.val ω i) : q.val (withClass T full ω j) j = 1 := by
    let ω' := withClass T full ω j
    have lim' := lim ω' j
    have hi' := (hv.1 ω i hp).1
    have l := tendsto_nhds_unique_of_forall (lim'.mul (lim ν i))
      (((tendsto_const_nhds (x := (1:ℝ))).sub lim').mul (lim ω i) |>.mul (lim ν j))
      (fun n => enlarge_identity T full (b n) (u n) ν ω hi hj hi' (exclude ω hp))
    rw [qi,mul_zero] at l
    have z₁ := (mul_eq_zero.mp l.symm).resolve_right hpos.ne'
    have z₂ := (mul_eq_zero.mp z₁).resolve_right hp.ne'
    exact (sub_eq_zero.mp z₂).symm
  have rev := reversed_of_mass_gap T h full hz hv (mass_gap T h full q i j exclude wins)
  exact (eq j i).not_lt rev

end CQL.HighSingleton
