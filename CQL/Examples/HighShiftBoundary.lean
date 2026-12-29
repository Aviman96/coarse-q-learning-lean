module

public import CQL.Dynamics.HighShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpness at the December mixing cutoff

Main Theorem 5 and the example after D.4, December 24, lines 4375–4384.
All four menus have probability 1/4. The example distinguishes the
valuation tie from positive support of every member of that tie.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.HighSingleton.Boundary

def support : MenuSupport (Fin 3) where
  menus := {{0}, {1}, {2}, univ}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

def level (i : Fin 3) : ℝ := if i = 2 then 0 else 1

def tree : ReducedTree (Fin 3) where
  support := support
  parameters := {
    mass := fun _ => 1/4
    mass_pos := fun _ => by norm_num
    sum_mass := by
      have count : support.menus.card = 4 := by decide
      norm_num [Finset.sum_const, count]
    payoff := fun p => level p.2.val }

def grand : Menu tree.support := ⟨univ, by decide⟩

theorem assumptions : Assumptions tree := by
  refine ⟨by decide, fun i j => ?_, by decide⟩
  by_cases he : i = j
  · exact he ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨he, grand,
      (mem_pairMenus tree i j).2 ⟨mem_univ _, mem_univ _⟩⟩

private theorem original {ω : Menu tree.support} {i : Fin 3} (hi : i ∈ ω.val) :
    payoff0 tree ω.val i = level i :=
  payoff0_of_mem tree ω.property hi

private theorem anchor_level (i : Fin 3) : anchor tree i = level i :=
  payoff0_of_mem tree (assumptions.singleton i) (mem_singleton_self i)

private theorem fourth (ω : Menu tree.support) : tree.parameters.mass ω = 1/4 := rfl

private theorem mass (i : Fin 3) : mass0 tree {i} = 1/4 := by
  rw [mass0_of_mem tree (assumptions.singleton i), fourth]

theorem covariance_zero : covarianceCutoff tree assumptions = 0 := by
  have cut (i : Fin 3) : localCutoff tree assumptions i = 0 := by
    have hl : low tree assumptions i = level i := by
      obtain ⟨ω, hω, he⟩ := Finset.exists_mem_eq_inf' (competitive_nonempty tree assumptions i)
        (fun ω => payoff0 tree ω.val i)
      exact he.trans (original ((mem_competitive tree).mp hω).1)
    have hu : high tree assumptions i = level i := by
      obtain ⟨ω, hω, he⟩ := Finset.exists_mem_eq_sup' (competitive_nonempty tree assumptions i)
        (fun ω => payoff0 tree ω.val i)
      exact he.trans (original ((mem_competitive tree).mp hω).1)
    rw [localCutoff, hl, hu, anchor_level, sub_eq_zero, div_eq_iff (alpha_pos tree assumptions i).ne']
    ring
  simp [covarianceCutoff, cut]

theorem welfare : menuWelfare tree = 3/4 := by
  have hs (i : Fin 3) : menuMax tree.support (payoff0 tree {i})
      (singletonRow tree assumptions i) = level i := by
    rw [← anchor_level]
    apply le_antisymm _ (le_menuMax _ _ _ (mem_singleton_self i))
    apply (menuMax_le_iff _ _ _ _).mpr
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact le_rfl
  have hg : menuMax tree.support (payoff0 tree grand.val) grand = 1 := by
    apply le_antisymm
    · apply (menuMax_le_iff _ _ _ _).mpr
      intro i hi
      rw [original hi]
      by_cases he : i = 2 <;> simp [level, he]
    · have h := le_menuMax tree.support (payoff0 tree grand.val) grand
        (show (0 : Fin 3) ∈ grand.val from mem_univ _)
      rw [original (show (0 : Fin 3) ∈ grand.val from mem_univ _)] at h
      simpa [level] using h
  have hr : (univ : Finset (Menu tree.support)) =
      {singletonRow tree assumptions 0, singletonRow tree assumptions 1,
        singletonRow tree assumptions 2, grand} := by decide
  rw [menuWelfare, hr, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  change 1/4 * menuMax _ (payoff0 tree {0}) (singletonRow tree assumptions 0)
    + (1/4 * menuMax _ (payoff0 tree {1}) (singletonRow tree assumptions 1)
    + (1/4 * menuMax _ (payoff0 tree {2}) (singletonRow tree assumptions 2)
    + 1/4 * menuMax _ (payoff0 tree grand.val) grand)) = _
  rw [hs, hs, hs, hg]
  norm_num [level]

theorem exact_threshold :
    singletonProbability tree = 3/4 ∧ mixingCutoff tree = 3 ∧ highShiftCutoff tree assumptions = 3 := by
  have least : leastAnchor tree = 0 := by
    apply le_antisymm
    · have h := leastAnchor_le tree 2
      simpa [anchor_level, level] using h
    · apply le_inf'
      intro i _
      rw [anchor_level]
      by_cases he : i = 2 <;> simp [level, he]
  have hQ : singletonProbability tree = 3/4 := by
    norm_num [singletonProbability, Fin.sum_univ_three, mass]
  have hm : mixingCutoff tree = 3 := by norm_num [mixingCutoff, welfare, least, hQ]
  exact ⟨hQ, hm, by norm_num [highShiftCutoff, covariance_zero, hm]⟩

private theorem observed (q : ChoiceProfile tree.support) (i : Fin 3) :
    selectionMass tree q i = (1 + q.val grand i) / 4 := by
  have dom : menusFor tree.support i = {singletonRow tree assumptions i, grand} := by
    fin_cases i <;> decide
  have ne : singletonRow tree assumptions i ∉ ({grand} : Finset (Menu tree.support)) := by
    fin_cases i <;> decide
  rw [selectionMass, dom, sum_insert ne, sum_singleton, single_probability, fourth, fourth]
  ring

private theorem reward (q : ChoiceProfile tree.support) (i : Fin 3) :
    profileRewardMass tree q i = selectionMass tree q i * level i := by
  rw [profileRewardMass, selectionMass, sum_mul]
  exact sum_congr rfl fun ω hω => by rw [original (mem_menusFor.mp hω)]

private theorem value {v : Valuation (Fin 3)} {q : ChoiceProfile tree.support}
    (h : ∀ i, v i * selectionMass (shift tree 3) q i = profileRewardMass (shift tree 3) q i)
    (i : Fin 3) : v i = level i + 3 / (1 + q.val grand i) := by
  have hbal := h i
  change v i * selectionMass tree q i = profileRewardMass (singletonShift tree (fun _ => 3)) q i at hbal
  rw [profileRewardMass_singletonShift, reward, mass, observed] at hbal
  have hp := q.nonneg grand i
  rw [← sub_eq_iff_eq_add', eq_div_iff (show 1 + q.val grand i ≠ 0 by linarith)]
  linarith

private theorem symmetric {v : Valuation (Fin 3)} {q : ChoiceProfile tree.support}
    (h : ∀ i, v i * selectionMass (shift tree 3) q i = profileRewardMass (shift tree 3) q i)
    (order : ∀ i j, v i < v j → q.val grand i ≤ q.val grand j) :
    q.val grand 0 = q.val grand 1 ∧ v 0 = v 1 ∧
    v 0 = 1 + 6 / (3 - q.val grand 2) ∧ v 2 = 3 / (1 + q.val grand 2) := by
  have monotone (i j : Fin 3) (he : level i = level j) :
      q.val grand i ≤ q.val grand j := by
    by_contra! hlt
    apply hlt.not_ge
    apply order
    rw [value h i, value h j, he]
    apply add_lt_add_right
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [q.nonneg grand j]) (by linarith)
  have he := le_antisymm (monotone 0 1 rfl) (monotone 1 0 rfl)
  have hs := q.sum_row_univ grand
  rw [Fin.sum_univ_three] at hs
  have hden : 3 - q.val grand 2 = 2 * (1 + q.val grand 0) := by linarith
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [value h 0, value h 1, he]
    rfl
  · rw [value h 0, hden]
    norm_num [level, div_mul_eq_div_div]
  · rw [value h 2]
    simp [level]

/-- At every finite sensitivity, including zero, the two equal-payoff
classes get identical probabilities and valuations. -/
theorem finite_values (β : Sensitivity) (v : Valuation (Fin 3))
    (hv : IsSVE (shift tree 3) β v) :
    let t := logit β v grand.val 2
    logit β v grand.val 0 = logit β v grand.val 1 ∧ v 0 = v 1 ∧
    v 0 = 1 + 6 / (3 - t) ∧ v 2 = 3 / (1 + t) := by
  let q := logitProfile tree.support β v
  have hg := ((isSVEPair_iff (shift tree 3) β v q).mpr ⟨rfl, hv⟩).2
  apply symmetric (q := q) ((balance_iff_positiveMass_consistency (shift tree 3) v q).mpr
    fun i _ => hg i)
  intro i j hij
  change logit β v grand.val i ≤ logit β v grand.val j
  rw [logit_of_mem _ _ (show i ∈ grand.val from mem_univ _),
    logit_of_mem _ _ (show j ∈ grand.val from mem_univ _)]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij.le β.property))
    (denom_pos β v ⟨i, mem_univ _⟩).le

/-- In fact every VE at the cutoff has this grand-menu profile. -/
theorem equilibrium_values {v : Valuation (Fin 3)} {q : ChoiceProfile tree.support}
    (hv : IsVE (shift tree 3) v q) :
    v = (fun _ => 3) ∧ q.val grand 0 = 1/2 ∧ q.val grand 1 = 1/2 ∧ q.val grand 2 = 0 := by
  have order (i j : Fin 3) (hij : v i < v j) : q.val grand i ≤ q.val grand j := by
    refine le_trans (le_of_not_gt fun hi => ?_) (q.nonneg grand j)
    exact hij.not_ge ((hv.1 grand i hi).2 j (mem_univ _))
  obtain ⟨he, hv01, hv0, hv2⟩ := symmetric hv.2 order
  have hc : q.val grand 2 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (q.nonneg grand 2) (Ne.symm hn)
    have hlt : v 2 < 3 := by
      rw [hv2, div_lt_iff₀ (by linarith)]
      linarith
    have hle : 3 ≤ v 0 := by
      rw [hv0, ← sub_le_iff_le_add', le_div_iff₀ (by linarith [q.le_one grand 2])]
      linarith
    exact (hlt.trans_le hle).not_ge ((hv.1 grand 2 hp).2 0 (mem_univ _))
  have hs := q.sum_row_univ grand
  rw [Fin.sum_univ_three] at hs
  norm_num [hc] at hv0 hv2
  refine ⟨?_, by linarith, by linarith, hc⟩
  funext i
  fin_cases i
  · exact hv0
  · exact hv01.symm.trans hv0
  · exact hv2

/-- The equilibrium path converges, but the only competitive menu assigns
zero mass to C. Thus one cannot weaken the strict inequality in D.4. -/
theorem cutoff_binds :
    ∃ (path : Sensitivity → Valuation (Fin 3)) (q : ChoiceProfile tree.support),
      (∀ β v, IsSVE (shift tree 3) β v ↔ v = path β) ∧
      Tendsto path atTop (𝓝 (fun _ => 3)) ∧
      Tendsto (fun β => logitProfile tree.support β (path β)) atTop (𝓝 q) ∧
      IsVE (shift tree 3) (fun _ => 3) q ∧
      q.val grand 0 = 1/2 ∧ q.val grand 1 = 1/2 ∧ q.val grand 2 = 0 ∧
      ∀ ω : Menu tree.support, 2 ≤ ω.val.card → ∃ i ∈ ω.val, q.val ω i = 0 := by
  obtain ⟨path, v, q, hu, hv, hq, he, _⟩ := selected_of_covariance tree assumptions
    (z := 3) (by rw [covariance_zero]; norm_num)
  obtain ⟨rfl, ha, hb, hc⟩ := equilibrium_values he
  refine ⟨path, q, hu, hv, hq, he, ha, hb, hc, ?_⟩
  have only : ∀ ω : Menu tree.support, 2 ≤ ω.val.card → ω = grand := by decide
  intro ω hω
  rw [only ω hω]
  exact ⟨2, mem_univ _, hc⟩

end CQL.HighSingleton.Boundary
