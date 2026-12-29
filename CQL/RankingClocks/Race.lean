module

public import CQL.RankingClocks.Survival
public import CQL.Core.Logit

/-! # Independent exponential clocks and absence of ties -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S] (θ : S → ℝ)

def clocks : Measure (S → ℝ) := Measure.pi fun i => expMeasure (Real.exp (θ i))

omit [DecidableEq S] in
theorem probability : IsProbabilityMeasure (clocks θ) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (Real.exp (θ i))) :=
    fun i => isProbabilityMeasure_expMeasure (Real.exp_pos _)
  unfold clocks
  infer_instance

omit [DecidableEq S] in
theorem marginal (i : S) :
    MeasurePreserving (fun x : S → ℝ => x i) (clocks θ) (expMeasure (Real.exp (θ i))) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (Real.exp (θ i))) :=
    fun i => isProbabilityMeasure_expMeasure (Real.exp_pos _)
  exact measurePreserving_eval (fun j => expMeasure (Real.exp (θ j))) i

omit [DecidableEq S] in
theorem independent : iIndepFun (fun i (x : S → ℝ) => x i) (clocks θ) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (Real.exp (θ i))) :=
    fun i => isProbabilityMeasure_expMeasure (Real.exp_pos _)
  exact iIndepFun_pi (μ := fun i => expMeasure (Real.exp (θ i)))
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

theorem logit_wins {m : Finset S} {i : S} (hi : i ∈ m) :
    (clocks θ).real (wins m i) = logit 1 θ m i := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (Real.exp (θ i))) :=
    fun i => isProbabilityMeasure_expMeasure (Real.exp_pos _)
  have he : 0 < ∑ j ∈ m, Real.exp (θ j) := Finset.sum_pos
    (fun j _ => Real.exp_pos _) ⟨i,hi⟩
  rw [measureReal_def,clocks,win_integral,race_integral (fun j => Real.exp_pos (θ j)) hi,
    ENNReal.toReal_ofReal (div_pos (Real.exp_pos _) he).le,logit_of_mem _ _ hi]
  simp [logitDenom]

theorem pair_race {i j : S} (h : i ≠ j) :
    (clocks θ).real {x | x i < x j} =
      Real.exp (θ i) / (Real.exp (θ i) + Real.exp (θ j)) := by
  have hw : {x : S → ℝ | x i < x j} = wins {i,j} i := by
    ext x
    simp [wins,h]
  rw [hw,logit_wins θ (by simp),logit_of_mem _ _ (by simp)]
  simp [logitDenom,h]

theorem no_ties : ∀ᵐ x ∂clocks θ, Injective x := by
  let := probability θ
  have hall : ∀ᵐ x ∂clocks θ, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    let A : Set (S → ℝ) := {x | x i < x j}
    let B : Set (S → ℝ) := {x | x j < x i}
    have ha : MeasurableSet A := measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    have hb : MeasurableSet B := measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have hd : Disjoint A B := Set.disjoint_left.mpr fun _ h₁ h₂ =>
      (show _ < _ from h₁).not_ge (le_of_lt h₂)
    have he : (clocks θ).real (A ∪ B) = 1 := by
      rw [measureReal_union hd hb,pair_race θ h,pair_race θ (Ne.symm h),add_comm (Real.exp (θ j)),
        ← add_div,div_self (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne']
    have hz : clocks θ (A ∪ B)ᶜ = 0 := by
      apply (measureReal_eq_zero_iff (by finiteness)).mp
      rw [probReal_compl_eq_one_sub (ha.union hb),he,sub_self]
    have hu : ∀ᵐ x ∂clocks θ, x ∈ A ∪ B := ae_iff.mpr hz
    filter_upwards [hu] with x hx _
    rcases hx with h₁|h₂
    · exact (show x i < x j from h₁).ne
    · exact (show x j < x i from h₂).ne'
  filter_upwards [hall] with x hx i j he
  exact Classical.byContradiction fun h => hx i j h he

end CQL.RankingClocks
