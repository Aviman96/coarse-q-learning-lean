module

public import CQL.Avoidance.Covariance
public import CQL.Avoidance.Stopping
import Mathlib.Tactic.Linarith

/-!
# The running test rarely reaches the stopping threshold

The bound is relative to each positive initial history event and is
uniform over the date inside the block.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {A : ℕ → Set Ω} {C B b : ℝ} {w : ℕ → ℂ} {E : Set Ω}

theorem Test.proxy_noise (h : Test P F X Y A C B b) (w : ℕ → ℂ) (N : ℕ) (q : ℝ) :
    Innovations P F (CQL.Avoidance.proxy A (weight w Y) N q) :=
  (h.proxy.weighted w).stopped h.known N q

omit [IsProbabilityMeasure P] in
theorem Test.proxy_step (h : Test P F X Y A C B b)
    (w : ℕ → ℂ) (N : ℕ) (q : ℝ) (k : ℕ) (ω : Ω) :
    ‖CQL.Avoidance.proxy A (weight w Y) N q k ω‖ ≤ ‖w k‖ * B := by
  refine (proxy_le _ _ _ _ _ _).trans ?_
  rw [weight_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.bounded _ _) (norm_nonneg _)

theorem Test.proxy_moment (h : Test P F X Y A C B b)
    (w : ℕ → ℂ) (N : ℕ) (q : ℝ) (hE : MeasurableSet[F 0] E) (k : ℕ) :
    (∫ ω in E, ‖stopped A (weight w Y) N q k ω‖^2 ∂P) ≤
      (∑ j ∈ Finset.range k, ‖w j‖^2)*B^2*P.real E := by
  rw [stopped_eq]
  have hg := h.proxy_noise w N q
  refine hg.energy hE (fun j => ?_) k
  have he (ω : Ω) : ‖CQL.Avoidance.proxy A (weight w Y) N q j ω‖^2 ≤ (‖w j‖*B)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h.proxy_step w N q j ω) _
  refine (integral_mono ((hg.moment j).norm.integrable_sq.integrableOn)
    (integrable_const _) he).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_pow,mul_comm]

theorem Test.cut_rare (h : Test P F X Y A C B b) (hE : MeasurableSet[F 0] E)
    {t K : ℝ} (ht : 0 < t) (hK : 0 < K) (hk : 4*B^2 ≤ K^2)
    (hw : ∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2)
    (N k : ℕ) :
    P.real (E ∩ {ω | K*t < ‖stopped A (weight w Y) N (K*t) k ω‖}) ≤ P.real E / 4 := by
  have hm := h.proxy_moment w N (K*t) hE k
  rw [stopped_eq] at hm ⊢
  have hs := (h.proxy_noise w N (K*t)).small_bad (E := E) k (mul_pos hK ht)
  refine (mul_le_mul_iff_right₀ (sq_pos_of_pos (mul_pos hK ht))).mp
    (hs.trans (hm.trans ?_))
  have hi := mul_le_mul_of_nonneg_right (hw k) (sq_nonneg B)
  have he : (∑ j ∈ Finset.range k, ‖w j‖^2)*B^2 ≤ (K*t)^2/4 := by
    linarith only [hi,mul_le_mul_of_nonneg_right hk (sq_nonneg t)]
  exact (mul_le_mul_of_nonneg_right he measureReal_nonneg).trans_eq (by ring)

end CQL.Avoidance
