module

public import CQL.Avoidance.TestBudget
public import CQL.Avoidance.Calibration

/-!
# Uniform separation of two observations on the retained histories

The constants are independent of calendar time, horizon, filtration,
initial event and the lengths of the two compared blocks.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem test_separation {C B b D : ℝ} (hC : 0 < C) (hB : 0 < B) (hb : 0 < b) (hD : 0 < D) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1/2 ∧
    ∀ {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ mΩ}
      {X Y : ℕ → Ω → ℂ} {A : ℕ → Set Ω} {w : ℕ → ℂ}
      {E G : Set Ω} {t : ℝ} {N n : ℕ},
      Test P F X Y A C B b → MeasurableSet[F 0] E → 0 < P.real E → 0 < t →
      (∀ k, ∑ j ∈ Finset.range k, ‖w j‖^2 ≤ t^2) →
      D*t^2 ≤ ∑ j ∈ Finset.range N, ‖w j‖^2 → N ≤ n →
      (∀ k < N, P.real (E ∩ (A k)ᶜ) ≤ P.real E / 4) →
      MeasurableSet G → P.real (E ∩ Gᶜ) ≤ η*P.real E →
      ∃ i ∈ G, ∃ j ∈ G, ε*t < dist (accumulate (weight w X) n i)
        (accumulate (weight w X) n j) := by
  let K := 2*B
  have hK : 0 < K := mul_pos two_pos hB
  have hk : 4*B^2 ≤ K^2 := le_of_eq (by unfold K; ring)
  obtain ⟨ε,hε,η,hη,hη',hs⟩ :=
    dispersion (Ω := Ω) (add_pos hK hB) hC (show 0 < b*D/2 by positivity)
  refine ⟨ε,hε,η,hη,hη',?_⟩
  intro P _ F X Y A w E G t N n h hE hp ht hw hd hn ha hm hr
  have he : (P.restrict E).real univ = P.real E := by
    rw [Measure.real_def,Measure.restrict_apply_univ,Measure.real_def]
  have hg : (P.restrict E).real Gᶜ ≤ η*(P.restrict E).real univ := by
    rw [he,Measure.real_def,Measure.restrict_apply hm.compl,inter_comm]
    exact hr
  have hx := (h.main.weighted w).acc_moment n
  have hy := (h.proxy_noise w N (K*t)).acc_moment n
  have hc := h.observation_bound hE hC hw n
  have hu := h.test_budget hE hb ht hK hk hw hd hn ha
  rw [← he] at hp hc hu
  obtain ⟨i,hi,j,hj,hij⟩ := hs hp hm.compl ht hx.norm.integrable_sq.integrableOn
    (hy.integrable one_le_two).integrableOn (inner_integrable hx hy).integrableOn
    hc (h.bound hB hK ht hw N n) ((h.proxy_noise w N (K*t)).acc_zero hE n) hu hg
  exact ⟨i,not_not.mp hi,j,not_not.mp hj,hij⟩

end CQL.Avoidance
