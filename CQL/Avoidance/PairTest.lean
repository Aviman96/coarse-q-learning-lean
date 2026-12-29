module

public import CQL.Avoidance.Testing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A bounded centered test from a complex innovation

Use the direction of the observed innovation, set to zero at zero.
Subtracting the predictable conditional mean preserves the covariance.
Choose a bounded version at every point, including null histories.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def unit (z : ℂ) : ℂ := ‖z‖⁻¹ • z

theorem unit_bound (z : ℂ) : ‖unit z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [unit,hz]
  simp [unit,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem unit_score (z : ℂ) : ⟪z,unit z⟫ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [unit,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp

theorem unit_measurable : Measurable unit :=
  measurable_id.norm.inv.smul measurable_id

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℂ}

def forecast (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ)
    (n : ℕ) (ω : Ω) : ℂ :=
  let v := P[unit ∘ X n | F n] ω
  if ‖v‖ ≤ 1 then v else 0

def boundedTest (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ)
    (n : ℕ) := unit ∘ X n - forecast P F X n

theorem forecast_known (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ) (n : ℕ) :
    Measurable[F n] (forecast P F X n) := by
  have hh : Measurable[F n] (P[unit ∘ X n | F n]) := stronglyMeasurable_condExp.measurable
  let : MeasurableSpace Ω := F n
  have h₁ : Measurable[F n] (fun _ : Ω => (1:ℝ)) := measurable_const
  have h₀ : Measurable[F n] (fun _ : Ω => (0:ℂ)) := measurable_const
  exact Measurable.ite (measurableSet_le hh.norm h₁) hh h₀

theorem forecast_bound (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ)
    (n : ℕ) (ω : Ω) : ‖forecast P F X n ω‖ ≤ 1 := by
  dsimp only [forecast]
  split
  · assumption
  simp

theorem boundedTest_norm (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ)
    (n : ℕ) (ω : Ω) : ‖boundedTest P F X n ω‖ ≤ 2 := by
  exact (norm_sub_le (unit (X n ω)) (forecast P F X n ω)).trans
    ((add_le_add (unit_bound _) (forecast_bound P F X n ω)).trans_eq one_add_one_eq_two)

variable [IsProbabilityMeasure P]

theorem forecast_mean (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℂ) (n : ℕ) : forecast P F X n =ᵐ[P] P[unit ∘ X n | F n] := by
  have hh : ∀ᵐ ω ∂P, ‖(unit ∘ X n) ω‖ ≤ 1 := .of_forall fun _ => unit_bound _
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := F n) hh] with ω hw
  exact ite_eq_left hw

theorem forecast_moment (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℂ) (n : ℕ) : MemLp (forecast P F X n) 2 P :=
  MemLp.of_bound ((forecast_known P F X n).mono (F.le _) le_rfl).aestronglyMeasurable
    1 (.of_forall (forecast_bound P F X n))

theorem Innovations.unit_moment (h : Innovations P F X) (n : ℕ) :
    MemLp (unit ∘ X n) 2 P :=
  MemLp.of_bound (unit_measurable.comp
    ((h.known n).mono (F.le _) le_rfl)).aestronglyMeasurable 1 (.of_forall fun _ => unit_bound _)

theorem Innovations.bounded (h : Innovations P F X) :
    Innovations P F (boundedTest P F X) where
  known n := (unit_measurable.comp (h.known n)).sub
    ((forecast_known P F X n).mono (F.mono (Nat.le_succ n)) le_rfl)
  moment n := (h.unit_moment n).sub (forecast_moment P F X n)
  centered n := by
    have hu := (h.unit_moment n).integrable one_le_two
    have hv := (forecast_moment P F X n).integrable one_le_two
    have hh := condExp_sub hu hv (F n)
    rw [condExp_of_stronglyMeasurable (F.le _) (forecast_known P F X n).stronglyMeasurable hv] at hh
    filter_upwards [hh,forecast_mean P F X n] with ω hw he
    change P[unit ∘ X n - forecast P F X n | F n] ω = 0
    rw [hw,Pi.sub_apply,he,sub_self]

end CQL.Avoidance
