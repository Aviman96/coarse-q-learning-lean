module

public import CQL.Avoidance.TestLower
import Mathlib.Tactic.Linarith

/-!
# A block of bounded innovations separates terminal observations

The observation may be read at any later finite date. The test only
uses the original block and its later covariances vanish.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {A : ℕ → Set Ω} {C B b : ℝ} {w : ℕ → ℂ} {E : Set Ω} {t K D : ℝ} {N n : ℕ}

theorem Test.observation_bound (h : Test P F X Y A C B b) (hE : MeasurableSet[F 0] E)
    (hC : 0 < C) (hw : ∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2) (n : ℕ) :
    (∫ ω in E, ‖accumulate (weight w X) n ω‖^2 ∂P) ≤ C*t^2*P.real E := by
  refine ((h.main.weighted w).energy hE (h.moment_bound w hE) n).trans ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw n) hC.le)
    measureReal_nonneg

omit [IsProbabilityMeasure P] in
theorem Test.bound (h : Test P F X Y A C B b) (hB : 0 < B) (hK : 0 < K) (ht : 0 < t)
    (hw : ∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2) (N n : ℕ) (ω : Ω) :
    ‖accumulate (CQL.Avoidance.proxy A (weight w Y) N (K*t)) n ω‖ ≤ (K+B)*t := by
  rw [add_mul]
  refine stopped_bound (mul_pos hK ht).le (mul_pos hB ht).le ?_ _ _
  intro k y
  have he : ‖w k‖^2 ≤ t^2 := by
    have hu := hw (k+1)
    rw [Finset.sum_range_succ] at hu
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hu
  rw [weight_apply,norm_mul,mul_comm B]
  exact mul_le_mul (le_of_sq_le_sq he ht.le) (h.bounded _ _) (norm_nonneg _) ht.le

theorem Test.test_budget (h : Test P F X Y A C B b) (hE : MeasurableSet[F 0] E)
    (hb : 0 < b) (ht : 0 < t) (hK : 0 < K) (hk : 4*B^2 ≤ K^2)
    (hw : ∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2)
    (hd : D*t^2 ≤ ∑ j ∈ Finset.range N, ‖w j‖^2) (hn : N ≤ n)
    (ha : ∀ k < N, P.real (E ∩ (A k)ᶜ) ≤ P.real E / 4) :
    (b*D/2)*t^2*P.real E ≤
      ∫ ω in E, ⟪accumulate (weight w X) n ω,
        accumulate (CQL.Avoidance.proxy A (weight w Y) N (K*t)) n ω⟫ ∂P := by
  have hg := h.proxy_noise w N (K*t)
  rw [(h.main.weighted w).covariance hg hE]
  have he : (b*D/2)*t^2*P.real E = D*t^2 * (b*(P.real E/2)) := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right hd (mul_nonneg hb.le
    (div_nonneg measureReal_nonneg (by norm_num)))).trans ?_
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun k hk' =>
    h.cross_step hE hb ht hK hk hw (Finset.mem_range.mp hk') (ha k (Finset.mem_range.mp hk')))
    (le_of_eq (Finset.sum_subset (Finset.range_mono hn) ?_))
  intro k _ hkn
  have h₀ : ¬ k < N := fun h' => hkn (Finset.mem_range.mpr h')
  simp [CQL.Avoidance.proxy,gated,keep,h₀]

end CQL.Avoidance
