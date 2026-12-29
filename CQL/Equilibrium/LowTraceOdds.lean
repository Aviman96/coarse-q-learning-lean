module

public import CQL.Equilibrium.LowTraceDeficit
public import CQL.Core.Equilibrium
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field

/-!
# December D.11, exclusion of ties

The lower odds estimate of lines 4871–4876 applies even if the rival
weakly outranks the selected class. Finitely many supported menus let us
exclude all such rivals simultaneously, before taking any limit.
-/

@[expose] public section
noncomputable section

open Filter
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- At distance at most C/β from u, the odds of any weakly superior
alternative at u are bounded below independently of β. -/
theorem rival_odds_lower {β : Sensitivity} (hβ : 0 < (β : ℝ))
    {u v : Valuation S} {C : ℝ} (close : ‖v - u‖ ≤ C / (β : ℝ))
    {ω : Finset S} {i j : S} (hi : i ∈ ω) (hj : j ∈ ω) (rival : u i ≤ u j) :
    Real.exp (-2 * C) ≤ logit β v ω j / logit β v ω i := by
  have coord (s : S) : |v s - u s| * (β : ℝ) ≤ C :=
    (le_div_iff₀ hβ).mp ((norm_le_pi_norm (v - u) s).trans close)
  rw [logit_of_mem _ _ hj, logit_of_mem _ _ hi,
    div_div_div_cancel_right₀ (denom_pos β v ⟨i,hi⟩).ne', ← Real.exp_sub, Real.exp_le_exp]
  linarith only [coord i, coord j, mul_le_mul_of_nonneg_right rival hβ.le,
    mul_le_mul_of_nonneg_right (le_abs_self (v i - u i)) hβ.le,
    mul_le_mul_of_nonneg_right (neg_le_abs (v j - u j)) hβ.le]

/-- At each positive sensitivity, a tied or superior rival forces a
nonvanishing contribution to the deficit from this one menu. -/
theorem rival_forces_deficit (T : ReducedTree S) {β : Sensitivity} (hβ : 0 < (β : ℝ))
    {u v : Valuation S} {C : ℝ} (close : ‖v - u‖ ≤ C / (β : ℝ)) (a : Selector T.support)
    (ω : Menu T.support) {j : S} (hj : j ∈ ω.val) (hne : j ≠ (a ω).val)
    (rival : u (a ω).val ≤ u j) :
    T.parameters.mass ω * (Real.exp (-2 * C) / (1 + Real.exp (-2 * C))) ≤
      selectorDeficit T (logitProfile T.support β v) a := by
  have h := rival_odds_lower hβ close (a ω).property hj rival
  have hp := (logit_pos_iff β v ω.val (a ω).val).mpr (a ω).property
  have hr := (le_div_iff₀ hp).mp h
  have hb := modal_coordinate_bound (logitProfile T.support β v) a ω j
  rw [pureProfile_apply, ite_eq_right hne, sub_zero, abs_of_nonneg
    ((logitProfile T.support β v).nonneg ω j)] at hb
  change logit β v ω.val j ≤ 1 - logit β v ω.val (a ω).val at hb
  refine le_trans ?_ (weighted_row_le_deficit T (logitProfile T.support β v) a ω)
  apply mul_le_mul_of_nonneg_left _ (T.parameters.mass_pos ω).le
  apply (div_le_iff₀ (add_pos zero_lt_one (Real.exp_pos _))).mpr
  change _ ≤ (1 - logit β v ω.val (a ω).val) * _
  linarith only [hr, hb]

/-- The same tail works for every selector, every candidate limit and
every valuation subject to the given two quantitative estimates. -/
theorem eventually_strict_of_deficit (T : ReducedTree S) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ β : Sensitivity in atTop, ∀ (u v : Valuation S) (a : Selector T.support),
      ‖v - u‖ ≤ C / (β : ℝ) →
      selectorDeficit T (logitProfile T.support β v) a ≤ (Fintype.card S : ℝ) / (β * d) →
      IsStrictSelector T.support u a := by
  have ht : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have rows (ω : Menu T.support) : ∀ᶠ β : Sensitivity in atTop,
      (Fintype.card S : ℝ) / (β * d) <
        T.parameters.mass ω * (Real.exp (-2 * C) / (1 + Real.exp (-2 * C))) :=
    ((ht.atTop_mul_const hd).const_div_atTop _).eventually_lt_const
      (mul_pos (T.parameters.mass_pos ω)
        (div_pos (Real.exp_pos _) (add_pos zero_lt_one (Real.exp_pos _))))
  filter_upwards [ht.eventually (eventually_gt_atTop 0), eventually_all.mpr rows] with β hβ hrows
  intro u v a close small ω j hj hne
  exact lt_of_not_ge fun rival =>
    (hrows ω).not_ge ((rival_forces_deficit T hβ close a ω hj hne rival).trans small)

end CQL.HighSingleton
