module

public import CQL.Avoidance.Dispersion
import Mathlib.Tactic.Linarith

/-!
# Choosing a confidence and an accuracy uniformly over history events

The constants are selected before the residence radius and the mesh.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory
open scoped RealInnerProductSpace

theorem dispersion_constants {B C c : ℝ} (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1/2 ∧ ∃ R > 0, 2*C < R^2 ∧ ∃ δ > 0,
      B*ε + δ*C + (B*R+B^2/δ)*η < c := by
  let R := C+1
  let δ := (c/4)/C
  let ε := (c/4)/B
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hε : 0 < ε := by unfold ε; positivity
  let D := B*R+B^2/δ
  have hD : 0 < D := by unfold D; positivity
  let η := min (1/2) ((c/4)/D)
  have he : D*η ≤ c/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (min_le_right _ _)
  have hb : B*ε = c/4 := mul_div_cancel₀ _ hB.ne'
  have hd : δ*C = c/4 := div_mul_cancel₀ _ hC.ne'
  refine ⟨ε,hε,η,by unfold η; positivity,min_le_left _ _,R,hR,?_,δ,hδ,?_⟩
  · unfold R
    nlinarith
  · change B*ε + δ*C + D*η < c
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem dispersion {B C c : ℝ} (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1/2 ∧
    ∀ {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} {X Y : Ω → ℂ} {t : ℝ},
      0 < μ.real univ → MeasurableSet S → 0 < t →
      Integrable (fun ω => ‖X ω‖^2) μ → Integrable Y μ →
      Integrable (fun ω => ⟪X ω,Y ω⟫) μ →
      (∫ ω, ‖X ω‖^2 ∂μ) ≤ C*t^2*μ.real univ →
      (∀ ω, ‖Y ω‖ ≤ B*t) → (∫ ω, Y ω ∂μ) = 0 →
      c*t^2*μ.real univ ≤ ∫ ω, ⟪X ω,Y ω⟫ ∂μ →
      μ.real S ≤ η*μ.real univ →
      ∃ i ∉ S, ∃ j ∉ S, ε*t < dist (X i) (X j) := by
  obtain ⟨ε,hε,η,hη,hη',R,hR,hr,δ,hδ,hd⟩ := dispersion_constants hB hC hc
  refine ⟨ε,hε,η,hη,hη',?_⟩
  intro μ _ S X Y t hm hS ht hi hj hk hx hy hz hu hs
  by_contra! h
  have he := test_bound hm hS ht hB hR hr hδ hε hη' hi hj hk hx hy hz hs h
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd (sq_pos_of_pos ht))
    hm).not_ge (hu.trans he)

end CQL.Avoidance
