module

public import CQL.Welfare.IllustrationEquilibrium
public import CQL.Equilibrium.HighSensitivity
import Mathlib.Tactic.Linarith

/-! Appendix F.10, physical pp. 103–104. The equilibrium family's limiting
valuation is a strict VE. Its selected policy earns one half on the two menus. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL

/-- The gap to each rival stays strictly negative along scores tending to a
menu-wise strict limit, including scores that move with the sensitivity. -/
theorem IsStrictSelector.tendsto_logitProfile_of_scores {S : Type*} [Fintype S] [DecidableEq S]
    {H : MenuSupport S} {p : Valuation S} {a : Selector H} (ha : IsStrictSelector H p a)
    {v : Sensitivity → Valuation S} (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun β => logitProfile H β (v β)) atTop (𝓝 (pureProfile a)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro ω
  apply tendsto_pi_nhds.mpr
  intro i
  let w := (a ω).val
  let z (β : Sensitivity) (s : S) := v β s + -v β w
  have rates (s : S) (hs : s ∈ ω.val) : Tendsto (fun β : Sensitivity => Real.exp ((β : ℝ) * z β s)) atTop
      (𝓝 (if s = w then 1 else 0)) := by
    by_cases eq : s = w
    · subst s; simp [z]
    · rw [ite_eq_right eq]
      have hn : p s - p w < 0 := sub_neg.mpr (ha ω s hs eq)
      exact Real.tendsto_exp_atBot.comp (Prominence.sensitivity_tendsto.atTop_mul_neg hn
        ((tendsto_pi_nhds.mp hv s).sub (tendsto_pi_nhds.mp hv w)))
  have hd : Tendsto (fun β => logitDenom β (z β) ω.val) atTop (𝓝 1) := by
    simpa [logitDenom,show w ∈ ω.val from (a ω).property] using tendsto_finsetSum ω.val rates
  change Tendsto (fun β => logit β (v β) ω.val i) atTop (𝓝 (if i = w then 1 else 0))
  by_cases hi : i ∈ ω.val
  · have H := (rates i hi).div hd one_ne_zero
    rw [div_one] at H
    exact H.congr fun β => (logit_of_mem β (z β) hi).symm.trans (logit_add_const β (v β) (-(v β w)) ω.val i)
  · have hne : i ≠ w := fun e => hi (e ▸ (a ω).property)
    simp [hi,hne]

namespace ConflictingMenus.Illustration
open Label Prominence

theorem root_tendsto_zero {c : Sensitivity → ℝ} (hc : ∀ β, c β = target β (c β)) :
    Tendsto c atTop (𝓝 0) := by
  have hlim := (expValue_tendsto_zero (x := 1/2-3/5) (by norm_num)).add
    (expValue_tendsto_zero (x := 2/5-3/5) (by norm_num))
  rw [zero_add] at hlim
  apply squeeze_zero' _ _ hlim
  · exact (eventually_gt_atTop (0 : Sensitivity)).mono fun β hb => ((root_bounds β (hc β)).2 hb).1.le
  filter_upwards [eventually_gt_atTop (0 : Sensitivity)] with β hb
  have hup := ((root_bounds β (hc β)).2 hb).2.le
  have et : expValue β (c β) ≤ expValue β (1/2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hup β.coe_nonneg)
  have d : expValue β (3/5) ≤ denominator β (c β) := by
    unfold denominator; linarith [expValue_pos β (c β),expValue_pos β (2/5)]
  rw [expValue_sub,expValue_sub, ←add_div]
  calc
    c β = (expValue β (c β) + expValue β (2/5)) / denominator β (c β) := hc β
    _ ≤ (expValue β (1/2) + expValue β (2/5)) / expValue β (3/5) :=
      div_le_div₀ (add_pos (expValue_pos _ _) (expValue_pos _ _)).le (add_le_add et le_rfl) (expValue_pos _ _) d

theorem limiting_policy (v : Sensitivity → Valuation Label) (hv : ∀ β, IsSVE illustration.tree β (v β)) :
    let p := illustration.scores 0
    let q := pureProfile outsideSelector
    Tendsto v atTop (𝓝 p) ∧ IsStrictVE illustration.tree p ∧ IsStrictSelector support p outsideSelector ∧
      IsVE illustration.tree p q ∧ (outsideSelector menuAC).val = A ∧ (outsideSelector menuBC).val = B ∧
      Tendsto (fun β => logitProfile support β (v β)) atTop (𝓝 q) ∧
      Tendsto (fun β => welfare illustration.tree (logitProfile support β (v β))) atTop (𝓝 (1/2)) ∧
      coarseWelfare illustration.tree = 7/10 ∧ (1/2 : ℝ) < 7/10 := by
  have h (β) := (sve_iff β).mp (hv β)
  have hClim := root_tendsto_zero (fun β => (h β).2)
  have vlim : Tendsto v atTop (𝓝 (illustration.scores 0)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    cases s with
    | A => exact tendsto_const_nhds.congr fun β => (congrFun (h β).1 A).symm
    | B => exact tendsto_const_nhds.congr fun β => (congrFun (h β).1 B).symm
    | C => exact hClim
  have strict : IsStrictSelector support (illustration.scores 0) outsideSelector := illustration.outside_strict
  have qlim := strict.tendsto_logitProfile_of_scores vlim
  have hn : Tendsto (fun n : ℕ => (n : Sensitivity)) atTop atTop := tendsto_natCast_atTop_atTop
  have ve := isVE_of_tendsto_logitProfile illustration.tree hn (fun n => hv (n : Sensitivity)) (vlim.comp hn) (qlim.comp hn)
  have inj : Function.Injective (illustration.scores 0) := by
    intro i j eq
    cases i <;> cases j <;> first | rfl | norm_num [Family.scores,illustration] at eq
  have wlim := ((continuous_welfare illustration.tree).tendsto _).comp qlim
  rw [illustration_outside_policy.2.2] at wlim
  exact ⟨vlim,⟨outsideSelector,strict,ve,inj.injOn⟩,strict,ve,illustration_outside_policy.1,
    illustration_outside_policy.2.1,qlim,wlim,illustration_values.1,by norm_num⟩

end ConflictingMenus.Illustration
end CQL
