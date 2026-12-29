module

public import CQL.Avoidance.Orthogonality
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Multiplying both innovations by a deterministic complex weight

The covariance is multiplied by the squared modulus. A predictive
gate can discard the auxiliary increment outside the local experiment.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

theorem rotation (a x y : ℂ) : ⟪a*x,a*y⟫ = ‖a‖^2 * ⟪x,y⟫ := by
  have h := norm_add_sq_real (a*x) (a*y)
  rw [← mul_add,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,norm_add_sq_real] at h
  linarith only [h]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {A : ℕ → Set Ω} {C B b : ℝ}

def weight (w : ℕ → ℂ) (X : ℕ → Ω → ℂ) (k : ℕ) := w k • X k

omit mΩ in
@[simp] theorem weight_apply (w : ℕ → ℂ) (X : ℕ → Ω → ℂ) (k : ℕ) (ω : Ω) :
    weight w X k ω = w k * X k ω := rfl

theorem Innovations.weighted (h : Innovations P F X) (w : ℕ → ℂ) :
    Innovations P F (weight w X) := by
  refine ⟨fun k => (h.known k).const_smul _,fun k => (h.moment k).const_smul _,fun k => ?_⟩
  refine (condExp_smul (μ := P) (w k) (X k) (F k)).trans ?_
  filter_upwards [h.centered k] with ω ho
  simp [Pi.smul_apply,ho]

def gated (A : ℕ → Set Ω) (X : ℕ → Ω → ℂ) (k : ℕ) := (A k).indicator (X k)

theorem Innovations.gate [IsFiniteMeasure P] (h : Innovations P F X) (hm : ∀ k, MeasurableSet[F k] (A k)) :
    Innovations P F (gated A X) := by
  refine ⟨fun k => (h.known k).indicator (F.mono (Nat.le_succ k) _ (hm k)),
    fun k => (h.moment k).indicator (F.le k _ (hm k)).nullMeasurableSet,fun k => ?_⟩
  refine (condExp_indicator ((h.moment k).integrable one_le_two) (hm k)).trans ?_
  filter_upwards [h.centered k] with ω ho
  by_cases hw : ω ∈ A k
  · rw [indicator_of_mem hw,ho]
  · exact indicator_of_notMem hw _

structure Test (P : Measure Ω) (F : Filtration ℕ mΩ) (X Y : ℕ → Ω → ℂ)
    (A : ℕ → Set Ω) (C B b : ℝ) : Prop where
  main : Innovations P F X
  proxy : Innovations P F Y
  known : ∀ k, MeasurableSet[F k] (A k)
  moment : ∀ k E, MeasurableSet[F k] E →
    (∫ ω in E, ‖X k ω‖^2 ∂P) ≤ C * P.real E
  bounded : ∀ k ω, ‖Y k ω‖ ≤ B
  excite : ∀ k E, MeasurableSet[F k] E → E ⊆ A k →
    b * P.real E ≤ ∫ ω in E, ⟪X k ω,Y k ω⟫ ∂P

variable {E : Set Ω}

theorem Test.moment_bound (h : Test P F X Y A C B b) (w : ℕ → ℂ)
    (hE : MeasurableSet[F 0] E) (k : ℕ) :
    (∫ ω in E, ‖weight w X k ω‖^2 ∂P) ≤ ‖w k‖^2 * C * P.real E := by
  simp_rw [weight_apply,norm_mul,mul_pow]
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.moment k E (F.mono (Nat.zero_le k) _ hE))
    (sq_nonneg _)

theorem Test.cross (h : Test P F X Y A C B b) (w : ℕ → ℂ)
    (hE : MeasurableSet[F 0] E) {k : ℕ} {S : Set Ω} (hm : MeasurableSet[F k] S)
    (hs : S ⊆ A k) :
    ‖w k‖^2 * (b * P.real (E ∩ S)) ≤
      ∫ ω in E, ⟪weight w X k ω,S.indicator (weight w Y k) ω⟫ ∂P := by
  have he (ω : Ω) : ⟪weight w X k ω,S.indicator (weight w Y k) ω⟫ =
      S.indicator (fun v => ‖w k‖^2 * ⟪X k v,Y k v⟫) ω := by
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw,indicator_of_mem hw,weight_apply,weight_apply,rotation]
    · simp [hw]
  simp_rw [he]
  rw [integral_indicator (F.le k _ hm),Measure.restrict_restrict (F.le k _ hm),
    inter_comm S E,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.excite k _ ((F.mono (Nat.zero_le k) _ hE).inter hm)
    (fun _ hx => hs hx.2)) (sq_nonneg _)

end CQL.Avoidance
