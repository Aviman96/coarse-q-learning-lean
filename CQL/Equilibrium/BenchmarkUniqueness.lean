module

public import CQL.Equilibrium.Benchmark
public import CQL.Equilibrium.Existence

/-!
# Uniqueness with nonnegative singleton premia

A direct comparison for C.1. At a class maximizing the difference of
two valuation vectors, propensity cannot go down. With a nonnegative
premium the target of that class cannot go up. At two fixed points
this forces every coordinate difference to be nonpositive.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (β : Sensitivity) {v w : Valuation S} {i : S}

omit [Fintype S] in
theorem logit_at_max (h : ∀ j, v j - w j ≤ v i - w i) (ω : Finset S) :
    logit β w ω i ≤ logit β v ω i := by
  by_cases hi : i ∈ ω
  · rw [← logit_add_const β w (v i - w i),logit_of_mem _ _ hi,logit_of_mem _ _ hi]
    simp only [show w i + (v i - w i) = v i by ring]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (denom_pos β v ⟨i,hi⟩)
    exact Finset.sum_le_sum fun j _ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.mp (h j))) β.coe_nonneg)
  · simp [hi]

variable (T : ReducedTree S)

theorem propensity_at_max (h : ∀ j, v j - w j ≤ v i - w i) :
    propensity T β w i ≤ propensity T β v i :=
  Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (logit_at_max β h ω.val) (T.parameters.mass_pos ω).le

theorem assessment_at_max {b : S → ℝ} (hb : Benchmark T b) (hd : 0 ≤ premium T b i)
    (h : ∀ j, v j - w j ≤ v i - w i) : assessment T β v i ≤ assessment T β w i := by
  rw [assessment_identity T β v hb,assessment_identity T β w hb]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hd (propensity_pos T β w i)
    (propensity_at_max β T h))

theorem equilibrium_comparison {b : S → ℝ} (hb : Benchmark T b) (hd : ∀ j, 0 ≤ premium T b j)
    (hv : IsSVE T β v) (hw : IsSVE T β w) : v ≤ w := by
  intro i
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ (fun j => v j - w j)
    ⟨i,Finset.mem_univ _⟩
  have cmp := assessment_at_max β T hb (hd s) (fun j => hs j (Finset.mem_univ _))
  rw [← (show v = assessment T β v from hv),← (show w = assessment T β w from hw)] at cmp
  exact sub_nonpos.mp ((hs i (Finset.mem_univ _)).trans (sub_nonpos.mpr cmp))

theorem unique_nonnegative {b : S → ℝ} (hb : Benchmark T b) (hd : ∀ i, 0 ≤ premium T b i) :
    ∃! v, IsSVE T β v := by
  obtain ⟨v,_,hv⟩ := exists_isSVE_mem_payoffBox T β
  exact ⟨v,hv,fun _ hw => le_antisymm (equilibrium_comparison β T hb hd hw hv)
    (equilibrium_comparison β T hb hd hv hw)⟩

end CQL.Regularity
