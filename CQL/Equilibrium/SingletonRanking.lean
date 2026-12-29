module

public import CQL.Equilibrium.SingletonShareMargin
public import Mathlib.Order.Preorder.Finite

/-! Proposition D.13(ii), all strict rankings. The selector and its physical
selection masses are fixed before constructing the consistent valuations. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def Represents (r : ClassRanking S) (v : Valuation S) : Prop := ∀ i j, r i < r j ↔ v i < v j

omit [DecidableEq S] in
theorem Represents.injective {r : ClassRanking S} {v : Valuation S} (rep : Represents r v) : Function.Injective v := by
  intro i j he
  apply r.injective
  exact le_antisymm (le_of_not_gt fun h => ((rep j i).1 h).ne he.symm) (le_of_not_gt fun h => ((rep i j).1 h).ne he)

omit [DecidableEq S] in
theorem Represents.ranking_unique {r t : ClassRanking S} {v : Valuation S}
    (hr : Represents r v) (ht : Represents t v) : r = t := by
  have strict : StrictMono (fun k => t (r.symm k)) := by
    intro i j hij
    apply (ht _ _).2
    apply (hr _ _).1
    simpa only [Equiv.apply_symm_apply] using hij
  apply Equiv.ext
  intro i
  simpa only [Equiv.symm_apply_apply,Function.id_def] using (congrFun strict.eq_id (r i)).symm

theorem strictSelector_of_order (r : ClassRanking S) {v : Valuation S}
    (lt : ∀ i j, r i < r j → v i < v j) : IsStrictSelector T.support v (rankingSelector T.support r) := by
  intro ω i hi hne
  have bound := rankingSelector_max T.support r ω i hi
  exact lt _ _ (lt_of_le_of_ne bound (fun he => hne (r.injective he)))

def rankingValues (r : ClassRanking S) (z : ℝ) : Valuation S := fun s =>
  let q := pureProfile (rankingSelector T.support r)
  baseMean T q s + singletonShare T q s*z

/-- The gap estimate holds for every ordered pair of the preassigned ranking. -/
theorem rankingValues_gap (full : FullMonotone T) (two : 2 ≤ Fintype.card S)
    (hc : 0 < shareMargin T) (r : ClassRanking S) {z : ℝ} (hz : z ≤ 0) {i j : S} (lt : r i < r j) :
    -2*magnitude T + (-z)*shareMargin T ≤ rankingValues T r z j - rankingValues T r z i := by
  let q := pureProfile (rankingSelector T.support r)
  let h := full.assumptions T two
  let score := fun s => ((r s).val : ℝ)
  have order (a b : S) (h : r a < r b) : score a < score b := by
    change ((r a).val : ℝ) < ((r b).val : ℝ)
    exact_mod_cast (show (r a).val < (r b).val from h)
  have greedy : Greedy T.support score q := ((strictSelector_of_order T r order).greedy_iff q).2 rfl
  have gap := mass_gap_of_greedy_unequal T h full greedy (order i j lt)
  have share := mul_le_mul_of_nonneg_right (singleton_share_gap T h hc q gap) (neg_nonneg.mpr hz)
  change -2*magnitude T + (-z)*shareMargin T ≤
    (baseMean T q j + singletonShare T q j*z) - (baseMean T q i + singletonShare T q i*z)
  linarith only [share,(baseMean_bounds T h q j).1,(baseMean_bounds T h q i).2]

/-- Actual frozen-selector payoff balance at the original signed singleton shifts. -/
theorem rankingValues_balance (h : Assumptions T) (r : ClassRanking S) (z : ℝ) (s : S) :
    rankingValues T r z s * selectionMass (shift T z) (pureProfile (rankingSelector T.support r)) s =
      profileRewardMass (shift T z) (pureProfile (rankingSelector T.support r)) s := by
  let q := pureProfile (rankingSelector T.support r)
  have pos := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  rw [profileRewardMass_singletonShift]
  change (profileRewardMass T q s/selectionMass T q s + mass0 T {s}/selectionMass T q s*z)*selectionMass T q s = _
  field_simp [pos.ne']
  rfl

/-- D.13.p3 for every strict total order and the actual VE induced by its selector. -/
theorem ranking_near_low (full : FullMonotone T) (two : 2 ≤ Fintype.card S) (hc : 0 < shareMargin T)
    {z : ℝ} (hz : z < -(2*magnitude T/shareMargin T)) (r : ClassRanking S) :
    Represents r (rankingValues T r z) ∧ IsStrictVE (shift T z) (rankingValues T r z) := by
  have zp : z ≤ 0 := hz.le.trans (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) (magnitude_nonneg T)) hc.le))
  have bound : 2*magnitude T < -z*shareMargin T := (div_lt_iff₀ hc).1 (by linarith only [hz])
  have strict (i j : S) (lt : r i < r j) : rankingValues T r z i < rankingValues T r z j := by
    have gap := rankingValues_gap T full two hc r zp lt
    linarith only [gap,bound]
  have rep : Represents r (rankingValues T r z) := by
    intro i j
    refine ⟨strict i j,fun vlt => ?_⟩
    rcases lt_trichotomy (r i) (r j) with lower | eq | higher
    · exact lower
    · exact (vlt.ne (congrArg (rankingValues T r z) (r.injective eq))).elim
    · exact (vlt.not_gt (strict j i higher)).elim
  have sel := strictSelector_of_order T r strict
  let q := pureProfile (rankingSelector T.support r)
  exact ⟨rep,rankingSelector T.support r,sel,⟨(sel.greedy_iff q).2 rfl,rankingValues_balance T (full.assumptions T two) r z⟩,
    rep.injective.injOn⟩

end CQL.HighSingleton
