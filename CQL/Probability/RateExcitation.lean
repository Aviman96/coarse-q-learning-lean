module

public import CQL.Examples.RateSource
public import CQL.Probability.EscapeExcitation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Excitation after scaling the projected increment

The first-coordinate difference between the two AB incidence means is
1 / (s a). Since s ≤ 1, the unscaled lower bound still works. Conditioning
uses the actual menu and arm law on the whole pre-menu history.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust
open Probability

namespace RateSource
variable {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ} {s : ℝ} (h : RateSource θ β p s)
include h

theorem raw_AB_abs (z : State) :
    1/θ.a ≤ |(θ.rateMap β p s (escapeOutcome 0 θ.u - z)).1| +
      |(θ.rateMap β p s (escapeOutcome 1 θ.v - z)).1| := by
  have he : θ.rateMap β p s (escapeOutcome 0 θ.u - z) -
      θ.rateMap β p s (escapeOutcome 1 θ.v - z) = s⁻¹ • ((1/θ.a, 0) : ℝ × ℝ) := by
    rw [← map_sub, sub_sub_sub_cancel_right]
    change s⁻¹ • escapeAxes (θ.escapeProjection β p (escapeOutcome 0 θ.u - escapeOutcome 1 θ.v)) = _
    rw [θ.escapeOutcome_AB, θ.escapeProjection_lift h.invertible, escapeAxes_apply]
    simp
  have he' := congrArg Prod.fst he
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at he'
  have hl : 1/θ.a ≤ s⁻¹ * (1/θ.a) := by
    rw [le_inv_mul_iff₀ h.positive]
    exact mul_le_of_le_one_left (one_div_nonneg.mpr θ.a_pos.le) h.small
  rw [← he'] at hl
  exact hl.trans ((le_abs_self _).trans (abs_sub _ _))

theorem raw_AB_local :
    ∃ σ : ℝ, 0 < σ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : State, ‖z - θ.escapePoint p‖ < δ →
        σ ≤ θ.a * logit β (z.2/z.1) ab 0 * |(θ.rateMap β p s (escapeOutcome 0 θ.u - z)).1| +
          θ.a * logit β (z.2/z.1) ab 1 * |(θ.rateMap β p s (escapeOutcome 1 θ.v - z)).1| := by
  have hp := θ.mem_of_field_zero h.stationary
  let σ := min p.1 (1-p.1) / 2
  have hσ : 0 < σ := half_pos (lt_min hp.1.1 (sub_pos.mpr hp.1.2))
  have ht : Tendsto (escapeShares β) (𝓝 (θ.escapePoint p)) (𝓝 p) := by
    have hc := (analyticAt_escapeShares β (θ.escapePoint_mem hp).1.1).continuousAt.tendsto
    rwa [θ.escapeShares_eq h.stationary] at hc
  have hq : σ < p.1 := (half_lt_self (lt_min hp.1.1
    (sub_pos.mpr hp.1.2))).trans_le (min_le_left _ _)
  have hr : σ < 1-p.1 := (half_lt_self (lt_min hp.1.1
    (sub_pos.mpr hp.1.2))).trans_le (min_le_right _ _)
  have hs := ht.fst_nhds.eventually_const_lt hq
  have hu := (ht.fst_nhds.const_sub 1).eventually_const_lt hr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hu)
  refine ⟨σ, hσ, δ, hδ, ?_⟩
  intro z hz
  have hm := hball (show z ∈ Metric.ball (θ.escapePoint p) δ by
    rwa [Metric.mem_ball, dist_eq_norm])
  rw [(logit_rows β (z.2/z.1)).1]
  calc
    σ = (θ.a * σ) * (1/θ.a) := by
      rw [mul_comm θ.a, mul_assoc, mul_div_cancel₀ _ θ.a_pos.ne', mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h.raw_AB_abs z) (mul_pos θ.a_pos hσ).le).trans (by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.1.le θ.a_pos.le) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2.le θ.a_pos.le) (abs_nonneg _)))

end RateSource

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ} {e : D.ActiveClass ≃ Classes}

theorem RateSource.physical_excitation {s : ℝ} (h : RateSource θ β p s)
    (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hz : ∀ k, Measurable[beforeMenu X k] (escapeState D e X κ v₀ k))
    (hj : ∀ k, MemLp (fun x => (escapeJump D e X κ v₀ (θ.rateMap β p s) k x).1) 2 P) :
    ∃ b : ℝ, 0 < b ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k, ∀ᵐ x ∂P, ‖escapeState D e X κ v₀ k x - θ.escapePoint p‖ < δ →
        b ≤ P[fun y => |(escapeJump D e X κ v₀ (θ.rateMap β p s) k y).1| | hs.filtration k] x := by
  obtain ⟨σ, hσ, δ, hδ, hlocal⟩ := h.raw_AB_local
  refine ⟨σ/2, half_pos hσ, δ, hδ, ?_⟩
  intro k
  have hi := (hj k).integrable one_le_two
  have hrow (i : Classes) (hi' : i ∈ ab) := escapeJump_incidence ht hs hm
    (θ.rateMap β p s) k (hz k) hi (w := ab) (by decide) hi'
  filter_upwards [hrow 0 (by decide), hrow 1 (by decide)] with x ha hb
  intro hx
  have ht' := hlocal _ hx
  have hmass : mass0 θ.tree ab = θ.a :=
    mass0_of_mem θ.tree (ω := ab) (by change ab ∈ support.menus; decide)
  dsimp only at ha hb
  rw [hmass, θ.payoff_table.1] at ha hb
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((ht'.trans (add_le_add ha hb)).trans_eq (mul_two _).symm)

end CQL.Cycling.Robust
