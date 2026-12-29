module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Filtration

/-!
# Orthogonality on arbitrary initial history events

We need the real pairing on the complex plane. The conditional centering
used below is under the original probability law, even when the ultimate
test uses a small history event.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}

structure Innovations (P : Measure Ω) (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ) : Prop where
  known : ∀ k, Measurable[F (k+1)] (X k)
  moment : ∀ k, MemLp (X k) 2 P
  centered : ∀ k, P[X k | F k] =ᵐ[P] 0

def accumulate (X : ℕ → Ω → ℂ) : ℕ → Ω → ℂ
  | 0 => 0
  | k+1 => accumulate X k + X k

omit mΩ in
theorem accumulate_succ (X : ℕ → Ω → ℂ) (k : ℕ) (ω : Ω) :
    accumulate X (k+1) ω = accumulate X k ω + X k ω := rfl

omit mΩ in
theorem accumulate_sum (X : ℕ → Ω → ℂ) (k : ℕ) (ω : Ω) :
    accumulate X k ω = ∑ j ∈ Finset.range k, X j ω := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih => rw [accumulate_succ,ih,Finset.sum_range_succ]

theorem Innovations.acc_known (h : Innovations P F X) (k : ℕ) :
    Measurable[F k] (accumulate X k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact (ih.mono (F.mono (Nat.le_succ k)) le_rfl).add (h.known k)

theorem Innovations.acc_moment (h : Innovations P F X) (k : ℕ) :
    MemLp (accumulate X k) 2 P := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih => exact ih.add (h.moment k)

theorem inner_integrable {x y : Ω → ℂ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    Integrable (fun ω => ⟪x ω,y ω⟫) P := by
  refine (hx.norm.integrable_mul hy.norm).mono'
    (hx.aestronglyMeasurable.inner hy.aestronglyMeasurable) ?_
  exact .of_forall fun _ => norm_inner_le_norm _ _

variable [IsProbabilityMeasure P] {E : Set Ω}

theorem Innovations.orthogonal (h : Innovations P F Y) (hE : MeasurableSet[F 0] E)
    (k : ℕ) {x : Ω → ℂ} (hx : MemLp x 2 P) (hm : Measurable[F k] x) :
    (∫ ω in E, ⟪x ω,Y k ω⟫ ∂P) = 0 := by
  have hi := inner_integrable hx (h.moment k)
  rw [← setIntegral_condExp (F.le k) hi (F.mono (Nat.zero_le k) _ hE)]
  refine Eq.trans (b := ∫ _ in E, (0 : ℝ) ∂P) (integral_congr_ae ?_) (by simp)
  apply ae_restrict_of_ae
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    hm.stronglyMeasurable hi ((h.moment k).integrable one_le_two),h.centered k] with ω hw hz
  change P[fun ω => ⟪x ω,Y k ω⟫ | F k] ω = ⟪x ω,P[Y k | F k] ω⟫ at hw
  change P[Y k | F k] ω = 0 at hz
  rw [hw,hz,inner_zero_right]

theorem Innovations.zero (h : Innovations P F X) (hE : MeasurableSet[F 0] E)
    (k : ℕ) : (∫ ω in E, X k ω ∂P) = 0 := by
  rw [← setIntegral_condExp (F.le k) ((h.moment k).integrable one_le_two)
    (F.mono (Nat.zero_le k) _ hE)]
  refine Eq.trans (b := ∫ _ in E, (0 : ℂ) ∂P) (integral_congr_ae ?_) (by simp)
  exact ae_restrict_of_ae (h.centered k)

theorem Innovations.acc_zero (h : Innovations P F X) (hE : MeasurableSet[F 0] E)
    (k : ℕ) : (∫ ω in E, accumulate X k ω ∂P) = 0 := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih =>
    simp_rw [accumulate_succ]
    rw [integral_add ((h.acc_moment k).integrable one_le_two).integrableOn
      ((h.moment k).integrable one_le_two).integrableOn,ih,h.zero hE k,add_zero]

end CQL.Avoidance
