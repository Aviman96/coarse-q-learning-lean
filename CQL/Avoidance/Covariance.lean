module

public import CQL.Avoidance.Orthogonality

/-!
# Finite covariance identities under the history restriction
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {E : Set Ω}

theorem Innovations.covariance (h : Innovations P F X) (g : Innovations P F Y)
    (hE : MeasurableSet[F 0] E) (n : ℕ) :
    (∫ ω in E, ⟪accumulate X n ω,accumulate Y n ω⟫ ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω in E, ⟪X k ω,Y k ω⟫ ∂P := by
  induction n with
  | zero => simp [accumulate]
  | succ k ih =>
    have h₁ := (inner_integrable (h.acc_moment k) (g.acc_moment k)).integrableOn (s := E)
    have h₂ := (inner_integrable (h.acc_moment k) (g.moment k)).integrableOn (s := E)
    have h₃ := (inner_integrable (g.acc_moment k) (h.moment k)).integrableOn (s := E)
    have h₄ := (inner_integrable (h.moment k) (g.moment k)).integrableOn (s := E)
    have hu : IntegrableOn (fun ω => ⟪accumulate X k ω,accumulate Y k ω⟫ +
        ⟪accumulate X k ω,Y k ω⟫) E P := h₁.add h₂
    have hv : IntegrableOn (fun ω => ⟪accumulate Y k ω,X k ω⟫ + ⟪X k ω,Y k ω⟫) E P :=
      h₃.add h₄
    simp_rw [accumulate_succ,inner_add_left,inner_add_right,
      real_inner_comm (accumulate Y k _) (X k _)]
    rw [integral_add hu hv,integral_add h₁ h₂,integral_add h₃ h₄,
      g.orthogonal hE k (h.acc_moment k) (h.acc_known k),
      h.orthogonal hE k (g.acc_moment k) (g.acc_known k),
      zero_add,add_zero,Finset.sum_range_succ,ih]

theorem Innovations.square (h : Innovations P F X)
    (hE : MeasurableSet[F 0] E) (n : ℕ) :
    (∫ ω in E, ‖accumulate X n ω‖^2 ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω in E, ‖X k ω‖^2 ∂P := by
  simpa only [real_inner_self_eq_norm_sq] using h.covariance h hE n

theorem Innovations.energy (h : Innovations P F X)
    (hE : MeasurableSet[F 0] E) {w : ℕ → ℂ} {C : ℝ}
    (hu : ∀ k, (∫ ω in E, ‖X k ω‖^2 ∂P) ≤ ‖w k‖^2 * C * P.real E) (n : ℕ) :
    (∫ ω in E, ‖accumulate X n ω‖^2 ∂P) ≤
      (∑ k ∈ Finset.range n, ‖w k‖^2) * C * P.real E := by
  rw [h.square hE n,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => hu k

theorem Innovations.small_bad (h : Innovations P F X)
    (n : ℕ) {c : ℝ} (hc : 0 < c) :
    c^2 * P.real (E ∩ {ω | c < ‖accumulate X n ω‖}) ≤
      ∫ ω in E, ‖accumulate X n ω‖^2 ∂P := by
  let S := {ω | c < ‖accumulate X n ω‖}
  have hm : MeasurableSet S := measurableSet_lt measurable_const
    ((h.acc_known n).mono (F.le n) le_rfl).norm
  have he : ∀ ω, S.indicator (fun _ => c^2) ω ≤ ‖accumulate X n ω‖^2 := by
    intro ω
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      exact pow_le_pow_left₀ hc.le (le_of_lt hw) _
    · rw [indicator_of_notMem hw]
      exact sq_nonneg _
  have hb := integral_mono (μ := P.restrict E) ((integrable_const _).indicator hm)
    (h.acc_moment n).norm.integrable_sq.integrableOn he
  rw [integral_indicator_const _ hm,Measure.real_def,Measure.restrict_apply hm,
    inter_comm,smul_eq_mul,mul_comm] at hb
  exact hb

end CQL.Avoidance
