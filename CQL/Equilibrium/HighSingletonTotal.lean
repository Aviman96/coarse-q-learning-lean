module

public import CQL.Equilibrium.SingletonMassGap
public import CQL.Equilibrium.HighSingletonComparison

/-! Total indifference for every ordinary VE on the full, inclusion-monotone
menu domain. Appendix D.5, bound 2M₀/q², physical p. 73. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def magnitude : ℝ := univ.sup' (classes_nonempty T) fun s =>
  (menusFor T.support s).sup' (menusFor_nonempty T.support s) fun ω => |payoff0 T ω.val s|

theorem abs_payoff_le (s : S) (ω : Menu T.support) (hs : s ∈ ω.val) : |payoff0 T ω.val s| ≤ magnitude T :=
  (le_sup' (fun ν : Menu T.support => |payoff0 T ν.val s|) (mem_menusFor.mpr hs)).trans
    (le_sup' (fun r => (menusFor T.support r).sup' (menusFor_nonempty T.support r)
      (fun ν => |payoff0 T ν.val r|)) (mem_univ s))

theorem magnitude_nonneg : 0 ≤ magnitude T := by
  obtain ⟨s⟩ := T.support.nonempty_class
  obtain ⟨ω,hω⟩ := menusFor_nonempty T.support s
  exact (abs_nonneg _).trans (abs_payoff_le T s ω (mem_menusFor.mp hω))

def baseMean (q : ChoiceProfile T.support) (s : S) : ℝ := profileRewardMass T q s / selectionMass T q s

theorem baseMean_bounds (h : Assumptions T) (q : ChoiceProfile T.support) (s : S) :
    -magnitude T ≤ baseMean T q s ∧ baseMean T q s ≤ magnitude T := by
  have hd := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  unfold baseMean
  constructor
  · apply (le_div_iff₀ hd).2
    rw [mul_comm,selectionMass,profileRewardMass,Finset.sum_mul]
    exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ((abs_le.mp (abs_payoff_le T s ω (mem_menusFor.mp hω))).1)
      (mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s))
  · apply (div_le_iff₀ hd).2
    rw [mul_comm,selectionMass,profileRewardMass,Finset.sum_mul]
    exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ((abs_le.mp (abs_payoff_le T s ω (mem_menusFor.mp hω))).2)
      (mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s))

theorem shifted_value (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    {q : ChoiceProfile T.support} {v : Valuation S} (hv : IsVE (shift T z) v q) (s : S) :
    v s = baseMean T q s + (m/selectionMass T q s)*z := by
  have hd := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  have he := hv.2 s
  rw [profileRewardMass_singletonShift,full.mass] at he
  change v s * selectionMass T q s = profileRewardMass T q s + m*z at he
  rw [(eq_div_iff hd.ne').2 he,baseMean]
  ring

/-- A gap of one singleton mass in the sampling frequencies produces a reversed
strict valuation order above the explicit D.5 cutoff. -/
theorem reversed_of_mass_gap (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    (hz : 2*magnitude T/m^2 < z) {v : Valuation S} {q : ChoiceProfile T.support}
    (hv : IsVE (shift T z) v q) {i j : S} (gap : m + selectionMass T q i ≤ selectionMass T q j) :
    v j < v i := by
  let D := selectionMass T q
  have pos (s : S) : 0 < D s := ((mass0_pos_iff T _).2 (h.singleton s)).trans_le (singletonMass_le_selection T h q s)
  have le1 (s : S) : D s ≤ 1 := (selectionMass_le_availability T q s).trans (availability_le_one T s)
  have prodBound : D i * D j ≤ 1 := by simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (le1 i) (pos j).le).trans (show 1*D j ≤ 1 by simpa using le1 j)
  have gap' : m ≤ D j-D i := by change m+D i ≤ D j at gap; linarith
  have shareGap : m^2 ≤ m/D i-m/D j := by
    have eq : m/D i-m/D j = m*(D j-D i)/(D i*D j) := by field_simp [(pos i).ne',(pos j).ne']
    rw [eq]
    apply (le_div_iff₀ (mul_pos (pos i) (pos j))).2
    nlinarith only [mul_le_mul_of_nonneg_left gap' full.positive.le,
      mul_le_mul_of_nonneg_left prodBound (sq_nonneg m)]
  have mh := magnitude_nonneg T
  have m2 := sq_pos_of_pos full.positive
  have zp : 0 < z := (div_nonneg (by positivity) m2.le).trans_lt hz
  have bound := (div_lt_iff₀ m2).mp hz
  have shi := mul_le_mul_of_nonneg_right shareGap zp.le
  rw [shifted_value T h full hv j, shifted_value T h full hv i]
  change baseMean T q j + m/D j*z < baseMean T q i + m/D i*z
  linarith only [shi,bound,(baseMean_bounds T h q i).1,(baseMean_bounds T h q j).2]

/-- D.5.p1 / Main Proposition 2: every ordinary VE on the shifted tree is totally indifferent. -/
theorem all_equal (h : Assumptions T) {m z : ℝ} (full : MonotoneMenus T m)
    (hz : 2*magnitude T/m^2 < z) {v : Valuation S} {q : ChoiceProfile T.support} (hv : IsVE (shift T z) v q) :
    ∀ i j, v i = v j := by
  have impossible (i j : S) (rel : v i < v j) : False :=
    rel.not_gt (reversed_of_mass_gap T h full hz hv (mass_gap_of_greedy T h full hv.1 rel))
  exact fun i j => le_antisymm (le_of_not_gt (impossible j i)) (le_of_not_gt (impossible i j))

end CQL.HighSingleton
