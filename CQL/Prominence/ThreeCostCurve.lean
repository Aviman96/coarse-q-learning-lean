module

public import CQL.Prominence.CostValue
public import CQL.Prominence.DeterministicOptimum

/-! Proposition G.17, (G.58)–(G.61), appendix pp. 129–131. -/
@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence.ThreeCost

/-- The upper threshold of the sufficient closed interval. -/
def upperCost (q m : ℝ) : ℝ := m*(1-q)*(1+2*q)

/-- Limiting net profit on the policy curve that promotes only the high product. -/
def curve (q m c x : ℝ) : ℝ := (m*(1+2*q)*x/(1-q+q*x)-c*x)/3

theorem rate_range {M : Market 3} (h : ThreeSetup M) : threeRate M ∈ Ioo (0:ℝ) (1/2) := by
  have hD : 0 < 2*M.competitor-M.product 1-M.product 2 := by
    linarith [h.medium_lt,h.low,M.outside_lt_competitor]
  refine ⟨(three_outcome h).rate_mem.1,?_⟩
  unfold threeRate
  apply (div_lt_iff₀ hD).2
  linarith [h.pair_le,h.medium,h.low]

theorem upperCost_gt {q m : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m) : m < upperCost q m := by
  have hpos := mul_pos (mul_pos hm hq.1) (show 0 < 1-2*q by linarith [hq.2])
  unfold upperCost
  nlinarith only [hpos]

theorem curve_one (q m c : ℝ) : curve q m c 1 = (m*(1+2*q)-c)/3 := by simp [curve]

private theorem curve_difference {q m c x : ℝ} (hd : 0 < 1-q+q*x) :
    3*(curve q m c 1-curve q m c x) = (1-x)*(upperCost q m/(1-q+q*x)-c) := by
  rw [curve_one]
  unfold curve upperCost
  field_simp [hd.ne']
  ring

theorem strict_below_full {q m c x : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m)
    (hc : c ≤ upperCost q m) (hx : x ∈ Ico (0:ℝ) 1) : curve q m c x < curve q m c 1 := by
  have hd : 0 < 1-q+q*x := by linarith [hq.2,mul_nonneg hq.1.le hx.1]
  have hd' : 1-q+q*x < 1 := by nlinarith only [mul_pos hq.1 (sub_pos.mpr hx.2)]
  have hb : 0 < upperCost q m := hm.trans (upperCost_gt hq hm)
  have hcoef : c < upperCost q m/(1-q+q*x) := hc.trans_lt ((lt_div_iff₀ hd).2 (by nlinarith only [mul_pos hb (sub_pos.mpr hd')]))
  linarith only [curve_difference (m := m) (c := c) hd,mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hcoef)]

theorem reducing_high_improves {q m c : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 0 < m)
    (hc : upperCost q m < c) : ∃ x ∈ Ioo (0:ℝ) 1, curve q m c 1 < curve q m c x := by
  have hc' : 0 < c := (hm.trans (upperCost_gt hq hm)).trans hc
  let cut := ((upperCost q m)/c-(1-q))/q
  have hc₁ : cut < 1 := by
    apply (div_lt_iff₀ hq.1).2
    have hb : upperCost q m/c < 1 := (div_lt_one hc').2 hc
    linarith
  let x := (max 0 cut+1)/2
  have hm₁ : max 0 cut < 1 := max_lt (by norm_num) hc₁
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [x]; linarith [le_max_left 0 cut],by dsimp [x]; linarith⟩
  have higher : cut < x := by dsimp [x]; linarith [le_max_right 0 cut]
  have hcut := (div_lt_iff₀ hq.1).1 higher
  have hfrac : upperCost q m/c < 1-q+q*x := by nlinarith only [hcut]
  have hd : 0 < 1-q+q*x := by linarith [hq.2,mul_pos hq.1 hx.1]
  have hc₂ : upperCost q m/(1-q+q*x) < c := (div_lt_iff₀ hd).2 (by simpa only [mul_comm c] using (div_lt_iff₀ hc').1 hfrac)
  refine ⟨x,hx,?_⟩
  linarith only [curve_difference (m := m) (c := c) hd,mul_neg_of_pos_of_neg (sub_pos.mpr hx.2) (sub_neg.mpr hc₂)]

end CQL.Prominence.ThreeCost
