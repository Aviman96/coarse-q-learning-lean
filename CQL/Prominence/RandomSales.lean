module

public import CQL.Prominence.CostValue
public import CQL.Prominence.SparseOptima

/-! The uncapped program in Appendix G.5, (G.15), December pp. 122–123.
Its only payoff constraint is nonnegative outside-option surplus. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def randomSales (M : Market J) : Set (Fin J → ℝ) :=
  {d | (∀ i, d i ∈ Icc 0 1) ∧ 0 ≤ surplus M M.outside d}

def randomProfit (M : Market J) (p : Rule J) : ℝ := profit M (limitSales M p)
def randomValue (M : Market J) : ℝ := sSup (range (randomProfit M))

theorem random_sales_feasible (M : Market J) (p : Rule J) : limitSales M p ∈ randomSales M :=
  let h := (limitSales_feasible_and_frequency M p).1
  ⟨h.1,h.2.1⟩

theorem profit_monotone (M : Market J) : Monotone (profit M) := by
  intro a b h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (M.margin_nonneg i)) M.card_pos.le

theorem profit_strict_of_positive (M : Market J) (hm : ∀ i, 0 < M.margin i) {a b : Fin J → ℝ}
    (h : a ≤ b) (more : ∃ i, a i < b i) : profit M a < profit M b := by
  obtain ⟨j,hj⟩ := more
  apply div_lt_div_of_pos_right _ M.card_pos
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hm i).le) ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left hj (hm j)⟩

theorem negative_all_sales (M : Market J) : surplus M M.outside 1 < 0 := by
  rw [surplus_one]; exact mul_neg_of_pos_of_neg M.card_pos (sub_neg.mpr M.mean_lt_outside)

/-- Increasing a feasible vector towards the all-one vector exhausts the outside constraint.
All coordinates are weakly larger. If the original surplus was positive, one grows strictly. -/
theorem extend_to_binding (M : Market J) {d : Fin J → ℝ} (hd : d ∈ randomSales M) :
    ∃ z ∈ randomSales M, d ≤ z ∧ surplus M M.outside z = 0 ∧
      (0 < surplus M M.outside d → ∃ j, d j < z j) := by
  let a := surplus M M.outside d
  let b := -surplus M M.outside 1
  have ha : 0 ≤ a := hd.2
  have hb : 0 < b := neg_pos.mpr (negative_all_sales M)
  have den := add_pos_of_nonneg_of_pos ha hb
  let t := a/(a+b)
  have ht : 0 ≤ t := div_nonneg ha den.le
  have hu : t ≤ 1 := (div_le_one den).2 (le_add_of_nonneg_right hb.le)
  let z (i : Fin J) := t+(1-t)*d i
  have diff (i : Fin J) : z i-d i = t*(1-d i) := by dsimp [z]; ring
  have inc (i : Fin J) : d i ≤ z i := sub_nonneg.mp ((diff i).symm ▸ mul_nonneg ht (sub_nonneg.mpr (hd.1 i).2))
  have upper (i : Fin J) : z i ≤ 1 := by
    change t+(1-t)*d i ≤ 1
    linarith [(mul_le_mul_of_nonneg_left (hd.1 i).2 (sub_nonneg.mpr hu))]
  have bind : surplus M M.outside z = 0 := by
    rw [show z = (fun i => t+(1-t)*d i) from rfl,surplus_add_const]
    rw [show surplus M M.outside 1 = -b by simp [b]]
    change t * -b+(1-t)*a = 0
    dsimp only [t]
    field_simp [den.ne']; ring
  refine ⟨z,⟨fun i => ⟨(hd.1 i).1.trans (inc i),upper i⟩,bind.ge⟩,inc,bind,?_⟩
  intro pos
  have nonunit : ∃ i, d i < 1 := by
    by_contra! h
    have eq : d = 1 := funext (fun i => le_antisymm (hd.1 i).2 (h i))
    have impossible := negative_all_sales M
    rw [eq] at pos
    exact impossible.not_gt pos
  obtain ⟨j,hj⟩ := nonunit
  exact ⟨j,sub_pos.mp ((diff j).symm ▸ mul_pos (div_pos pos den) (sub_pos.mpr hj))⟩

theorem binding_sales_feasible (M : Market J) {d : Fin J → ℝ} (hd : d ∈ randomSales M) (h0 : surplus M M.outside d = 0) :
    d ∈ feasibleSales M := by
  refine ⟨hd.1,hd.2,?_⟩
  rw [outside_surplus_eq] at h0
  linarith [mul_nonneg (sub_nonneg.mpr M.outside_lt_competitor.le) (Finset.sum_nonneg (s := Finset.univ) fun i _ => (hd.1 i).1)]

private theorem random_eq_zero_cost (M : Market J) : randomValue M = costValue M 0 := by
  have e : randomProfit M = netProfit M 0 := by funext τ; simp [randomProfit,netProfit]
  rw [randomValue,costValue,e]

/-- G.5.p1: the original policy supremum is a maximum on the larger one-constraint allocation domain. -/
theorem random_program_maximum (M : Market J) : IsGreatest (profit M '' randomSales M) (randomValue M) := by
  have hw := costValue_isGreatest M (show (0:ℝ) ≤ 0 from le_rfl)
  obtain ⟨d,hd,he⟩ := hw.1
  refine ⟨⟨d,⟨hd.1,hd.2.1⟩,?_⟩,?_⟩
  · simpa only [allocationNet,zero_mul,sub_zero,random_eq_zero_cost] using he
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,inc,bind,_⟩ := extend_to_binding M hx
    apply (profit_monotone M inc).trans
    simpa only [allocationNet,zero_mul,sub_zero,random_eq_zero_cost] using allocationNet_le_costValue M (show (0:ℝ) ≤ 0 from le_rfl) (binding_sales_feasible M hz bind)

theorem random_value_lub (M : Market J) : IsLUB (range (randomProfit M)) (randomValue M) := by
  refine isLUB_csSup (range_nonempty _) ?_
  exact ⟨randomValue M,fun _ ⟨p,hp⟩ => hp ▸ (random_program_maximum M).2 ⟨_,random_sales_feasible M p,rfl⟩⟩

/-- G.5 replacement. Frequency is unrestricted. -/
theorem random_replacement (M : Market J) (p : Rule J) : ∃ r : Rule J, fractionalCount r ≤ 1 ∧ randomProfit M p ≤ randomProfit M r := by
  obtain ⟨r,hs,profit,_⟩ := one_state_improvement (equilibriumBranch_isBranch M) 1 none p
  exact ⟨r,hs,by simpa only [populationProfit,coarseRates,one_mul,sub_self,zero_mul,add_zero,
    randomProfit,limitSales] using profit⟩


/-- Main §4.2, footnote 36, for the equilibrium of each actual finite sensitivity. -/
theorem random_finite_optimum (M : Market J) (β : Sensitivity) :
    ∃ r : Rule J, fractionalCount r ≤ 1 ∧ ∀ p : Rule J,
      profit M (finiteSales M p β (equilibriumBranch M p β)) ≤
      profit M (finiteSales M r β (equilibriumBranch M r β)) := by
  obtain ⟨r, hr, hs⟩ := finite_sparse_optimum (equilibriumBranch_isBranch M) 1 none β
  refine ⟨r, by simpa [supportBound] using hs, fun p => ?_⟩
  have h := hr.1.2 p trivial
  change populationProfit M (equilibriumBranch M) 1 (some β) p ≤
    populationProfit M (equilibriumBranch M) 1 (some β) r at h
  simpa only [populationProfit,coarseRates,one_mul,sub_self,zero_mul,add_zero,finiteSales] using h

/-- Positive margins exclude slack at any maximizer of the outside-only program. -/
theorem random_optimizer_binds (M : Market J) (hm : ∀ i, 0 < M.margin i)
    {d : Fin J → ℝ} (hd : d ∈ randomSales M) (hv : profit M d = randomValue M) :
    surplus M M.outside d = 0 := by
  refine eq_of_le_of_ge (le_of_not_gt fun h => ?_) hd.2
  obtain ⟨z,hz,inc,_,more⟩ := extend_to_binding M hd
  exact (profit_strict_of_positive M hm inc (more h)).not_ge
    (((random_program_maximum M).2 ⟨z,hz,rfl⟩).trans_eq hv.symm)

end CQL.Prominence
