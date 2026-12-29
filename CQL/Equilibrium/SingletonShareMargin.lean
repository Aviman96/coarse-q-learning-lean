module

public import CQL.Equilibrium.HighSingletonTotal
public import CQL.Equilibrium.SingletonUnequalGap

/-! Appendix D.13, lines 2620–2700. All singleton masses may differ. The
uniform difference of observed singleton shares uses the unshifted menu law. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def leastSingletonMass : ℝ := univ.inf' (classes_nonempty T) (fun s => mass0 T {s})
def shareMargin : ℝ := (leastSingletonMass T)^2 - (largestSingletonMass T - leastSingletonMass T)
def singletonShare (q : ChoiceProfile T.support) (s : S) : ℝ := mass0 T {s}/selectionMass T q s

theorem leastSingletonMass_le (i : S) : leastSingletonMass T ≤ mass0 T {i} :=
  inf'_le _ (mem_univ i)

theorem leastSingletonMass_pos (h : Assumptions T) : 0 < leastSingletonMass T :=
  (Finset.lt_inf'_iff (classes_nonempty T)).2 fun i _ => (mass0_pos_iff T _).2 (h.singleton i)

theorem shifted_value_unequal (h : Assumptions T) {z : ℝ} {q : ChoiceProfile T.support} {v : Valuation S}
    (hv : IsVE (shift T z) v q) (s : S) : v s = baseMean T q s + singletonShare T q s*z := by
  have hd := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  have he := hv.2 s
  rw [profileRewardMass_singletonShift] at he
  change v s * selectionMass T q s = profileRewardMass T q s + mass0 T {s}*z at he
  rw [(eq_div_iff hd.ne').2 he,baseMean,singletonShare]
  ring

/-- The selected observations in the higher class include its own full singleton
mass in addition to the lower class's observations (equation D.15). -/
theorem singleton_share_gap (h : Assumptions T) (hc : 0 < shareMargin T) (q : ChoiceProfile T.support)
    {i j : S} (gap : mass0 T {j} + selectionMass T q i ≤ selectionMass T q j) :
    shareMargin T ≤ singletonShare T q i - singletonShare T q j := by
  let D := selectionMass T q
  let qₛ := fun s : S => mass0 T {s}
  let a := leastSingletonMass T
  let b := largestSingletonMass T
  have positive (s : S) : 0 < D s := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  have leOne (s : S) : D s ≤ 1 := (selectionMass_le_availability T q s).trans (availability_le_one T s)
  have lo (s : S) : a ≤ qₛ s := leastSingletonMass_le T s
  have hi (s : S) : qₛ s ≤ b := mass_le_largest T s
  have ha : 0 ≤ a := (leastSingletonMass_pos T h).le
  have spread : 0 ≤ b-a := sub_nonneg.mpr ((lo i).trans (hi i))
  have qprod : a*a ≤ qₛ i * qₛ j := mul_le_mul (lo i) (lo j) ha (ha.trans (lo i))
  have sample : qₛ j + D i ≤ D j := gap
  have fromGap := mul_le_mul_of_nonneg_left sample (ha.trans (lo i))
  have diff : a-b ≤ qₛ i-qₛ j := sub_le_sub (lo i) (hi j)
  have scale := mul_le_mul_of_nonneg_right diff (positive i).le
  have cap := mul_le_mul_of_nonneg_left (leOne i) spread
  have numerator : shareMargin T ≤ qₛ i*D j-qₛ j*D i := by
    change a^2-(b-a) ≤ _
    linarith only [fromGap,scale,cap,qprod]
  have den : D i*D j ≤ 1 := (mul_le_mul (leOne i) (leOne j) (positive j).le zero_le_one).trans_eq (one_mul _)
  change shareMargin T ≤ qₛ i/D i - qₛ j/D j
  rw [show qₛ i/D i-qₛ j/D j = (qₛ i*D j-qₛ j*D i)/(D i*D j) by field_simp [(positive i).ne',(positive j).ne']]
  apply (le_div_iff₀ (mul_pos (positive i) (positive j))).2
  exact ((mul_le_mul_of_nonneg_left den hc.le).trans_eq (mul_one _)).trans numerator

theorem reversed_of_unequal_gap (h : Assumptions T) (hc : 0 < shareMargin T) {z : ℝ}
    (hz : 2*magnitude T/shareMargin T < z) {v : Valuation S} {q : ChoiceProfile T.support}
    (ve : IsVE (shift T z) v q) {i j : S} (gap : mass0 T {j}+selectionMass T q i ≤ selectionMass T q j) : v j < v i := by
  have positive : 0 < z := (div_nonneg (mul_nonneg (by norm_num) (magnitude_nonneg T)) hc.le).trans_lt hz
  have margin := mul_le_mul_of_nonneg_right (singleton_share_gap T h hc q gap) positive.le
  have bound := (div_lt_iff₀ hc).mp hz
  rw [shifted_value_unequal T h ve i,shifted_value_unequal T h ve j]
  linarith only [margin,bound,(baseMean_bounds T h q i).1,(baseMean_bounds T h q j).2]

/-- D.13.p1 with unequal masses, at the exact strict cutoff and for every VE. -/
theorem all_equal_near (full : FullMonotone T) (two : 2 ≤ Fintype.card S) (hc : 0 < shareMargin T) {z : ℝ}
    (hz : 2*magnitude T/shareMargin T < z) {v : Valuation S} {q : ChoiceProfile T.support}
    (ve : IsVE (shift T z) v q) : ∀ i j, v i = v j := by
  have h := full.assumptions T two
  have impossible (i j : S) (lt : v i < v j) : False :=
    lt.not_gt (reversed_of_unequal_gap T h hc hz ve (mass_gap_of_greedy_unequal T h full ve.1 lt))
  exact fun i j => le_antisymm (le_of_not_gt (impossible j i)) (le_of_not_gt (impossible i j))

end CQL.HighSingleton
