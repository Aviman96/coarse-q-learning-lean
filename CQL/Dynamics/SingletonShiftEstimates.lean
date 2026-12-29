module

public import CQL.Dynamics.SingletonShiftBall

/-! December D.12. Exponential estimates with constants chosen before
the shift magnitude and sensitivity. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Metric
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def LowEstimates (a : Selector T.support) (r η C : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ (β : Sensitivity) (v : Valuation S),
    v ∈ closedBall (t • shareCenter T a) (t*r) →
    IsStrictSelector T.support v a ∧
    ‖assessment (shift T (-t)) β v - selectorValues T a (-t)‖ ≤
      C * t * Real.exp (-(((β:ℝ)*t)*η)) ∧
    ∀ i : S, (∑ k : S, |fderiv ℝ (assessment (shift T (-t)) β) v (Pi.single k 1) i|) ≤
      C * ((β:ℝ)*t) * Real.exp (-(((β:ℝ)*t)*η))

theorem low_estimates (h : Assumptions T) {H : Finset S} {a : Selector T.support}
    (ha : HitSelector T h H a) : ∃ r η C : ℝ, 0 < r ∧ 0 < η ∧ 0 < C ∧ LowEstimates T a r η C := by
  let u := shareCenter T a
  have sel : IsStrictSelector T.support u a := shareCenter_strict T h ha
  obtain ⟨r,η,hr,hη,gaps⟩ := exists_closedBall_strict_gaps T u
  obtain ⟨B,hB,weights⟩ := IsStrictSelector.tied_weight_bounds (T := T) sel
  let n : ℝ := Fintype.card S
  let M := 2 * magnitude T + 1
  let C := max (B*M) (n*(n+B)*M)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 < M := by unfold M; linarith only [magnitude_nonneg T]
  have hc : 0 < C := (mul_pos hB hm).trans_le (le_max_left _ _)
  have wins (i : S) : i ∈ WinningClasses a := coversClasses_of_fullSingletons a h.singleton i
  refine ⟨r,η,C,hr,hη,hc,?_⟩
  intro t ht β v hv
  let U := shift T (-t)
  let E := Real.exp (-((β:ℝ)*(t*η)))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hg := scaled_gaps ht' gaps hv
  have bound (i : S) := weights (mul_pos ht' hη) β v hg i (Or.inr (wins i))
  refine ⟨fun ω i hi ne => sub_pos.mp ((mul_pos ht' hη).trans_le (hg _ _ (sel ω i hi ne))),?_,?_⟩
  · rw [mul_assoc (β:ℝ) t η]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_pos hc ht').le he)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,← closest_at_selector T h sel]
    exact (assessment_error_le_weight_error_mul_span U β v u i).trans (calc
      _ ≤ B * E * (M*t) := mul_le_mul (bound i) (shifted_payoff_span T ht i)
        (sub_nonneg.mpr (payoffMin_le_max U i)) (mul_nonneg hB.le he)
      _ = B * M * t * E := by ring
      _ ≤ C * t * E := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht'.le) he)
  · intro i
    rw [mul_assoc (β:ℝ) t η]
    have estimate := IsStrictSelector.tied_subrow_bound (T := U) sel hg hB.le β i
      (fun _ => bound i) Finset.univ (fun _ _ => Or.inl (wins i))
    refine estimate.trans ?_
    apply mul_le_mul_of_nonneg_right _ he
    calc
      _ ≤ n * (n+B) * (M*t) * (β:ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shifted_payoff_span T ht i)
          (mul_nonneg hn (add_nonneg hn hB.le))) β.coe_nonneg
      _ = n * (n+B) * M * ((β:ℝ)*t) := by ring
      _ ≤ C * ((β:ℝ)*t) := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg β.coe_nonneg ht'.le)

end CQL.HighSingleton
