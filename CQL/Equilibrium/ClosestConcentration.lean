module

public import CQL.Equilibrium.HighSensitivity
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Order.Lattice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closest-loss concentration

Appendix B, Lemma B.4, lines 1014–1055 (physical PDF p. 60). Concentration
compares menu probabilities conditional on selecting a fixed class. The
valuation sequence can be arbitrary. The equilibrium hypothesis enters only
when the limiting conditional weights are used to value the class.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The exponential logit envelope for an available incidence, including zero sensitivity. -/
theorem logit_loss_envelope (H : MenuSupport S) (b : Sensitivity) (v : Valuation S)
    (i : Incidence H) :
    Real.exp (-((b : ℝ) * loss H v i)) / (Fintype.card S : ℝ) ≤ logit b v i.1.val i.2.val ∧
      logit b v i.1.val i.2.val ≤ Real.exp (-((b : ℝ) * loss H v i)) := by
  let M := menuMax H v i.1
  have hden : logitDenom b v i.1.val ≤ (Fintype.card S : ℝ) * Real.exp (b * M) := calc
    _ ≤ ∑ _r ∈ i.1.val, Real.exp (b * M) := Finset.sum_le_sum fun r hr =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_menuMax H v i.1 hr) b.coe_nonneg)
    _ = (i.1.val.card : ℝ) * Real.exp (b * M) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (Real.exp_pos _).le
  have hexp : Real.exp (-((b : ℝ) * loss H v i)) =
      Real.exp (b * v i.2.val) / Real.exp (b * M) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp [loss, M]
    ring
  obtain ⟨r, hr, hM⟩ := Finset.exists_mem_eq_sup' (H.menu_ne i.1.val i.1.property) v
  constructor
  · rw [hexp, div_div, logit_of_mem _ _ i.2.property]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (denom_pos b v ⟨_, i.2.property⟩)
      (by simpa only [mul_comm] using hden)
  · calc
      _ ≤ Real.exp (b * (v i.2.val - v r)) := logit_le_exp_gap b v _ hr
      _ = _ := by
        change Real.exp _ = Real.exp (-((b : ℝ) * (i.1.val.sup' _ v - v i.2.val)))
        rw [hM]
        congr 1
        ring

variable (T : ReducedTree S)

/-- Minimum loss over all supported menus containing the class. -/
def minimumMenuLoss (v : Valuation S) (s : S) : ℝ :=
  (menusFor T.support s).inf' (menusFor_nonempty T.support s)
    (fun ω => menuMax T.support v ω - v s)

/-- Least supported probability among the menus containing the class. -/
def minimumMenuMass (s : S) : ℝ :=
  (menusFor T.support s).inf' (menusFor_nonempty T.support s) T.parameters.mass

theorem minimumMenuMass_pos (s : S) : 0 < minimumMenuMass T s :=
  (Finset.lt_inf'_iff _).2 fun ω _ => T.parameters.mass_pos ω

theorem continuous_menuMax (H : MenuSupport S) (ω : Menu H) :
    Continuous (fun v : Valuation S => menuMax H v ω) :=
  Continuous.finset_sup'_apply (H.menu_ne ω.val ω.property) (fun r _ => continuous_apply r)

theorem continuous_minimumMenuLoss (s : S) : Continuous (fun v => minimumMenuLoss T v s) :=
  Continuous.finset_inf'_apply (menusFor_nonempty T.support s) fun ω _ =>
    (continuous_menuMax T.support ω).sub (continuous_apply s)

/-- On an available menu, closest membership is equality with the attained minimum. -/
theorem mem_closestMenus_iff_eq_minimumMenuLoss (v : Valuation S) {s : S} {ω : Menu T.support}
    (hs : s ∈ ω.val) :
    ω ∈ closestMenus T v s ↔ menuMax T.support v ω - v s = minimumMenuLoss T v s := by
  change ω ∈ (menusFor T.support s).filter _ ↔ _
  rw [Finset.mem_filter, and_iff_right (mem_menusFor.mpr hs)]
  exact ⟨fun h => le_antisymm (Finset.le_inf' _ _ h) (Finset.inf'_le _ (mem_menusFor.mpr hs)),
    fun h ν hν => h.le.trans (Finset.inf'_le _ hν)⟩

private theorem card_classes_pos (H : MenuSupport S) : 0 < (Fintype.card S : ℝ) := by
  have := H.nonempty_class
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)

/-- The conditioning denominator is bounded below at the *current* minimum loss.
Both factors are strictly positive at every finite sensitivity. -/
theorem propensity_lower_bound_minimumMenuLoss (b : Sensitivity) (v : Valuation S) (s : S) :
    minimumMenuMass T s / (Fintype.card S : ℝ) * Real.exp (-((b : ℝ) * minimumMenuLoss T v s)) ≤
      propensity T b v s := by
  obtain ⟨ω, hω, hmin⟩ := Finset.exists_mem_eq_inf' (menusFor_nonempty T.support s)
    (fun ν => menuMax T.support v ν - v s)
  have hs := mem_menusFor.mp hω
  have hlog := (logit_loss_envelope T.support b v ⟨ω, ⟨s, hs⟩⟩).1
  change minimumMenuLoss T v s = menuMax T.support v ω - v s at hmin
  calc
    _ = minimumMenuMass T s * (Real.exp (-((b : ℝ) * loss T.support v ⟨ω, ⟨s, hs⟩⟩)) /
        (Fintype.card S : ℝ)) := by rw [hmin]; unfold loss; ring
    _ ≤ T.parameters.mass ω * logit b v ω.val s := mul_le_mul (Finset.inf'_le _ hω) hlog
      (div_nonneg (Real.exp_pos _).le (card_classes_pos T.support).le) (T.parameters.mass_pos _).le
    _ ≤ _ := Finset.single_le_sum
      (fun ν _ => mul_nonneg (T.parameters.mass_pos ν).le (logit_nonneg b v ν.val s)) hω

theorem conditionalWeight_nonneg (b : Sensitivity) (v : Valuation S) (s : S) (ω : Menu T.support) :
    0 ≤ conditionalWeight T b v s ω :=
  div_nonneg (mul_nonneg (T.parameters.mass_pos ω).le (logit_nonneg b v ω.val s))
    (propensity_pos T b v s).le

/-- A set of available menus separated from the current minimum by a loss gap has
exponentially small total conditional probability. -/
theorem sum_conditionalWeight_le_exp_gap (b : Sensitivity) (v : Valuation S) (s : S)
    (A : Finset (Menu T.support)) (hA : A ⊆ menusFor T.support s) {gap : ℝ}
    (hgap : ∀ ω ∈ A, minimumMenuLoss T v s + gap ≤ menuMax T.support v ω - v s) :
    ∑ ω ∈ A, conditionalWeight T b v s ω ≤
      (Fintype.card S : ℝ) / minimumMenuMass T s * Real.exp (-((b : ℝ) * gap)) := by
  let d := minimumMenuLoss T v s
  let p := minimumMenuMass T s
  have hp : 0 < p := minimumMenuMass_pos T s
  have hcard := card_classes_pos T.support
  have hnum : ∑ ω ∈ A, T.parameters.mass ω * logit b v ω.val s ≤
      Real.exp (-((b : ℝ) * (d + gap))) := calc
    _ ≤ ∑ ω ∈ A, T.parameters.mass ω * Real.exp (-((b : ℝ) * (d + gap))) := by
      apply Finset.sum_le_sum
      intro ω hω
      apply mul_le_mul_of_nonneg_left _ (T.parameters.mass_pos ω).le
      exact (logit_loss_envelope T.support b v ⟨ω, ⟨s, mem_menusFor.mp (hA hω)⟩⟩).2.trans
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hgap ω hω) b.coe_nonneg)))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_of_le_one_left (Real.exp_pos _).le
      exact (Finset.sum_le_univ_sum_of_nonneg fun ω => (T.parameters.mass_pos ω).le).trans_eq
        T.parameters.sum_mass
  simp only [conditionalWeight, ← Finset.sum_div]
  calc
    _ ≤ Real.exp (-((b : ℝ) * (d + gap))) / (p / (Fintype.card S : ℝ) * Real.exp (-(b * d))) :=
      div_le_div₀ (Real.exp_pos _).le hnum (mul_pos (div_pos hp hcard) (Real.exp_pos _))
        (propensity_lower_bound_minimumMenuLoss T b v s)
    _ = _ := by
      rw [mul_add, neg_add, Real.exp_add]
      change _ = _ / p * _
      field_simp [hp.ne', hcard.ne', (Real.exp_pos (-(b * d))).ne']

/-- Any positive lower bound on the outside excess losses at the limit yields
the half-gap exponential estimate along a convergent valuation sequence. -/
theorem eventually_sum_conditionalWeight_outside_le_exp_gap
    (b : ℕ → Sensitivity) {u : ℕ → Valuation S} {v : Valuation S}
    (hu : Tendsto u atTop (𝓝 v)) (s : S) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω ∈ menusFor T.support s \ closestMenus T v s,
      minimumMenuLoss T v s + δ ≤ menuMax T.support v ω - v s) :
    ∀ᶠ j in atTop, ∑ ω ∈ menusFor T.support s \ closestMenus T v s,
      conditionalWeight T (b j) (u j) s ω ≤
      (Fintype.card S : ℝ) / minimumMenuMass T s * Real.exp (-((b j : ℝ) * (δ / 2))) := by
  let A := menusFor T.support s \ closestMenus T v s
  have hsep : ∀ᶠ j in atTop, ∀ ω ∈ A,
      minimumMenuLoss T (u j) s + δ / 2 ≤ menuMax T.support (u j) ω - u j s := by
    apply (eventually_all_finset A).2
    intro ω hω
    have hlim := ((((continuous_menuMax T.support ω).sub (continuous_apply s)).sub
      (continuous_minimumMenuLoss T s)).tendsto v).comp hu
    have hlt : δ / 2 < menuMax T.support v ω - v s - minimumMenuLoss T v s :=
      (half_lt_self hδ).trans_le (le_sub_iff_add_le'.mpr (hgap ω hω))
    exact (hlim.eventually_const_lt hlt).mono fun j hj => le_of_lt (lt_sub_iff_add_lt'.mp hj)
  exact hsep.mono fun j hj =>
    sum_conditionalWeight_le_exp_gap T (b j) (u j) s A Finset.sdiff_subset hj

/-- Lemma B.4, first assertion. No fixed-point or strictness hypothesis on the
valuation sequence is needed. The excluded menus are those outside the entire
closest-loss set at the limit. -/
theorem tendsto_sum_conditionalWeight_outside_closestMenus
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} {v : Valuation S}
    (hb : Tendsto b atTop atTop) (hu : Tendsto u atTop (𝓝 v)) (s : S) :
    Tendsto (fun j => ∑ ω ∈ menusFor T.support s \ closestMenus T v s,
      conditionalWeight T (b j) (u j) s ω) atTop (𝓝 0) := by
  let A := menusFor T.support s \ closestMenus T v s
  by_cases hA : A.Nonempty
  · obtain ⟨ω, hω, hmin⟩ := A.exists_min_image (fun ν => menuMax T.support v ν - v s) hA
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hω
    have hlt : minimumMenuLoss T v s < menuMax T.support v ω - v s :=
      lt_of_le_of_ne (Finset.inf'_le _ hmem) fun h =>
        hnot ((mem_closestMenus_iff_eq_minimumMenuLoss T v (mem_menusFor.mp hmem)).2 h.symm)
    let δ := menuMax T.support v ω - v s - minimumMenuLoss T v s
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hgap (ν : Menu T.support) (hν : ν ∈ A) :
        minimumMenuLoss T v s + δ ≤ menuMax T.support v ν - v s := by
      simpa only [δ, add_sub_cancel] using hmin ν hν
    have hexp : Tendsto (fun j => Real.exp (-((b j : ℝ) * (δ / 2)))) atTop (𝓝 0) := by
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((NNReal.tendsto_coe_atTop.2 hb).atTop_mul_const (half_pos hδ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hexp.const_mul ((Fintype.card S : ℝ) / minimumMenuMass T s))
      (Eventually.of_forall fun j => Finset.sum_nonneg fun ν _ =>
        conditionalWeight_nonneg T (b j) (u j) s ν)
    exact eventually_sum_conditionalWeight_outside_le_exp_gap T b hu s hδ hgap
  · change Tendsto (fun j => ∑ ω ∈ A, _) _ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-- Lemma B.4, second assertion. Each limiting equilibrium coordinate belongs
to the convex hull of all closest-menu payoffs for that class. -/
theorem IsLSVE.mem_convexHull_closestMenus {T : ReducedTree S} {v : Valuation S}
    (hv : IsLSVE T v) (s : S) : v s ∈ convexHull ℝ
      ((fun ω : Menu T.support => payoff0 T ω.val s) '' (closestMenus T v s : Set (Menu T.support))) := by
  obtain ⟨b, u, hb, hSVE, hu⟩ := hv
  let W (j : ℕ) := conditionalWeight T (b j) (u j) s
  have hbox (j : ℕ) : W j ∈ Icc (0 : Menu T.support → ℝ) 1 := by
    refine ⟨fun ω => conditionalWeight_nonneg T (b j) (u j) s ω, fun ω => ?_⟩
    exact (Finset.single_le_sum
      (fun ν _ => conditionalWeight_nonneg T (b j) (u j) s ν) (Finset.mem_univ ω)).trans_eq
      (sum_conditionalWeight_univ T (b j) (u j) s)
  obtain ⟨w, hw, φ, hφ, hW⟩ := isCompact_Icc.tendsto_subseq hbox
  have hcoord (ω : Menu T.support) : Tendsto (fun j => W (φ j) ω) atTop (𝓝 (w ω)) :=
    tendsto_pi_nhds.mp hW ω
  let A := menusFor T.support s \ closestMenus T v s
  have hzero : ∑ ω ∈ A, w ω = 0 := tendsto_nhds_unique
    (tendsto_finsetSum A fun ω _ => hcoord ω)
    ((tendsto_sum_conditionalWeight_outside_closestMenus T hb hu s).comp hφ.tendsto_atTop)
  have hout := (Finset.sum_eq_zero_iff_of_nonneg (fun ω (_ : ω ∈ A) => hw.1 ω)).mp hzero
  have hsub : closestMenus T v s ⊆ menusFor T.support s := Finset.filter_subset _ _
  have hmass : ∑ ω ∈ closestMenus T v s, w ω = 1 := calc
    _ = ∑ ω ∈ menusFor T.support s, w ω :=
      Finset.sum_subset hsub (fun ω hω hn => hout ω (Finset.mem_sdiff.mpr ⟨hω, hn⟩))
    _ = _ := tendsto_nhds_unique_of_forall (tendsto_finsetSum _ fun ω _ => hcoord ω)
      tendsto_const_nhds (fun j => sum_conditionalWeight T (b (φ j)) (u (φ j)) s)
  have hval : v s = ∑ ω ∈ closestMenus T v s, w ω * payoff0 T ω.val s := calc
    _ = ∑ ω ∈ menusFor T.support s, w ω * payoff0 T ω.val s :=
      tendsto_nhds_unique_of_forall ((tendsto_pi_nhds.mp hu s).comp hφ.tendsto_atTop)
        (tendsto_finsetSum _ fun ω _ => (hcoord ω).mul_const _)
        (fun j => (congrFun (hSVE (φ j)) s).trans (assessment_eq_weightedSum T _ _ s))
    _ = _ := (Finset.sum_subset hsub (fun ω hω hn => by
      rw [hout ω (Finset.mem_sdiff.mpr ⟨hω, hn⟩), zero_mul])).symm
  rw [hval]
  exact (convex_convexHull ℝ _).sum_mem (fun ω _ => hw.1 ω) hmass
    (fun ω hω => subset_convexHull ℝ _ ⟨ω, hω, rfl⟩)

end CQL
