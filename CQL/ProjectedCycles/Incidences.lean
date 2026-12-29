module

public import CQL.ProjectedCycles.Indicators
public import CQL.Probability.PersistentSampling
public import CQL.Dynamics.SmoothFields
import Mathlib.Tactic.Linarith

/-!
# Positive lower limiting frequencies

Support is defined by the reduced menu mass. No assertion about a
zero-mass menu, a missing class or a zero-probability implementation is
needed. The bound can depend on the realized path.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {w : Finset S} {s : S}

omit [MeasurableSpace A] [MeasurableSpace S] in
theorem incidence_floor (hw : 0 < rawMenuMass D w) (hs : s ∈ w) (β : Sensitivity)
    (v : ℕ → Valuation S) {B : ℝ} (hb : ∀ n, ‖D.restrictValuation (v n)‖ ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ rawMenuMass D w * logit β (v n) w s := by
  obtain ⟨ψ,hψ,hp⟩ := (Finset.sum_pos_iff_of_nonneg fun ψ _ => D.mass_nonneg ψ).mp hw
  have he := (Finset.mem_filter.mp hψ).2
  have hm : s ∈ ψ.val.image D.classOf := he.symm ▸ hs
  let i : D.ActiveClass := ⟨s,(D.mem_activeLabels s).mpr ⟨ψ,hp,hm⟩⟩
  let f := fun u : Valuation D.ActiveClass => logit β u (D.classMenu ψ) i
  have hc : Continuous f := (contDiff_logit _ _ _).continuous
  have hu (n : ℕ) : D.restrictValuation (v n) ∈ Metric.closedBall (0:Valuation D.ActiveClass) B :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb n)
  obtain ⟨u,_,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,hu 0⟩ hc.continuousOn
  have hpos : 0 < f u := (logit_pos_iff _ _ _ _).mpr ((D.mem_classMenu ψ i).mpr hm)
  refine ⟨_,mul_pos hw hpos,fun n => mul_le_mul_of_nonneg_left ?_ hw.le⟩
  have hx : f (D.restrictValuation (v n)) = logit β (v n) w s := by
    unfold f
    rw [D.logit_classMenu_of_pos _ _ hp,he]
  exact (hmin (hu n)).trans_eq hx

theorem lower_average {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ k, a k ≤ 1) (hl : ∀ k, c ≤ b k)
    (h : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (a k - b k)) / (n:ℝ))
      atTop (𝓝 0)) :
    0 < liminf (fun n : ℕ => (∑ k ∈ Finset.range n, a k) / (n:ℝ)) atTop := by
  refine (half_pos hc).trans_le (le_liminf_of_le ?_ ?_)
  · apply isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hsum := Finset.sum_le_card_nsmul (Finset.range n) a 1 (fun k _ => hu k)
    rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))]
    simpa using hsum
  · filter_upwards [h.eventually (Ioi_mem_nhds (show -(c/2) < 0 by linarith)),
      eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hsum : (n:ℝ) * c ≤ ∑ k ∈ Finset.range n, b k := by
      simpa using Finset.sum_le_sum (s := Finset.range n) (fun k _ => hl k)
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn'
    change -(c/2) < _ / (n:ℝ) at hn
    rw [Finset.sum_sub_distrib,lt_div_iff₀ hpos] at hn
    exact (le_div_iff₀ hpos).mpr (by linarith)

theorem ObjectiveSampling.positive_occurrences (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ w : Finset S, 0 < rawMenuMass D w → ∀ s ∈ w,
      0 < liminf (fun n : ℕ => (∑ k ∈ Finset.range n, occurrence D X w s k x) / (n:ℝ)) atTop := by
  simp only [ae_all_iff]
  intro w hw s hs
  filter_upwards [h.activeBoundednessAndSampling hm,h.occurrence_law hw hs] with x hx hl
  obtain ⟨B,hB⟩ := hx.2.1
  obtain ⟨c,hc,hc'⟩ := incidence_floor hw hs β (fun k => pathValue X κ v₀ k x) hB
  refine lower_average hc (fun k => ?_) hc' hl
  by_cases hk : x ∈ observed D X k ⁻¹' incidenceCell w s <;> simp [occurrence,hk]

end CQL.Probability
