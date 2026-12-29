module

public import CQL.Probability.EscapePathStep
public import CQL.Math.EscapePotential
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A conditional second moment for the full projected increment

December 24, E.2(iii), lines 5433 and 5499, cf. A.10, lines 2553–2570.
The sufficient-state increment includes both predictable drift and
realized noise. The prior and the labeling need no additional conditions.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace CQL.Cycling.Robust
open Probability

theorem escape_energy_projection (L : State →L[ℝ] (ℝ × ℝ)) (H z : State) :
    Escape.energy (L (H-z)) ≤ 4 * ‖L‖^2 * (‖H‖^2 + ‖z‖^2) := by
  let v := L (H-z)
  have ha := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le v)
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le v)
  simp only [Real.norm_eq_abs, sq_abs] at ha hb
  have hc : ‖v‖ ≤ ‖L‖ * (‖H‖ + ‖z‖) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  have hd := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hc
  change v.1^2 + v.2^2 ≤ _
  linarith only [ha, hb, hd, mul_nonneg (sq_nonneg ‖L‖) (sq_nonneg (‖H‖ - ‖z‖))]

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {κ : Prior S} {v₀ : Valuation S}

/-- At most one class indicator is nonzero. The sup norm estimate also
holds on arbitrary histories where no retained class was chosen. -/
theorem escapeDraw_sq_le (D : ObjectiveModel A S) (e : D.ActiveClass ≃ Classes)
    (X : Draws Ω A S) (k : ℕ) (x : Ω) :
    ‖escapeDraw D e X k x‖^2 ≤ 1 + reward X k x ^ 2 := by
  have hi : ‖(escapeDraw D e X k x).1‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    dsimp only [escapeDraw, choiceIndicator, visitIndicator]
    split <;> norm_num
  have hr : ‖(escapeDraw D e X k x).2‖ ≤ |reward X k x| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    dsimp only [escapeDraw, indicatedReward, choiceIndicator, visitIndicator]
    split <;> simp
  have h : ‖escapeDraw D e X k x‖ ≤ max 1 |reward X k x| := max_le_max hi hr
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h).trans ?_
  rcases le_total 1 |reward X k x| with hr | hr
  · rw [max_eq_right hr, sq_abs]
    exact le_add_of_nonneg_left zero_le_one
  · rw [max_eq_left hr, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem escapeJump_energy_le (D : ObjectiveModel A S) (e : D.ActiveClass ≃ Classes)
    (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (L : State →L[ℝ] (ℝ × ℝ)) (k : ℕ) (x : Ω) :
    Escape.energy (escapeJump D e X κ v₀ L k x) ≤
      4 * ‖L‖^2 * (1 + reward X k x ^ 2 + ‖escapeState D e X κ v₀ k x‖^2) :=
  (escape_energy_projection L _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (escapeDraw_sq_le D e X k x) _) (by positivity))

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P]
  {β : Sensitivity} {M₂ : ℝ}

/-- The physical pre-reward moment bound also holds before the menu. -/
theorem escape_reward_sq_condExp (hs : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (k : ℕ) :
    ∀ᵐ x ∂P, P[fun y => reward X k y ^ 2 | hs.filtration k] x ≤ M₂ := by
  have hmono := condExp_mono (m := hs.filtration k) integrable_condExp (integrable_const M₂)
    (hs.selectedRewardMoments hm k).2.2
  rw [condExp_const (hs.filtration.le k)] at hmono
  exact (condExp_condExp_of_le (beforeMenu_le_beforeReward X k)
    (hs.beforeReward_le k)).symm.le.trans hmono

/-- Global conditional bound in terms of the norm of the known current state. -/
theorem escapeJump_energy_condExp (hs : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (e : D.ActiveClass ≃ Classes)
    (L : State →L[ℝ] (ℝ × ℝ)) (k : ℕ)
    (hj : MemLp (escapeJump D e X κ v₀ L k) 2 P)
    (hz : MemLp (escapeState D e X κ v₀ k) 2 P)
    (hf : Measurable[beforeMenu X k] (escapeState D e X κ v₀ k)) :
    ∀ᵐ x ∂P, P[fun y => Escape.energy (escapeJump D e X κ v₀ L k y) | hs.filtration k] x ≤
      4 * ‖L‖^2 * (1 + M₂ + ‖escapeState D e X κ v₀ k x‖^2) := by
  let F := hs.filtration k
  let _ : MeasurableSpace Ω := mΩ
  let J := escapeJump D e X κ v₀ L k
  let c := 4 * ‖L‖^2
  let U (x : Ω) := reward X k x ^ 2
  let Z (x : Ω) := ‖escapeState D e X κ v₀ k x‖^2
  let T := (fun _ : Ω => (1:ℝ)) + U
  have hi : Integrable (fun y => Escape.energy (J y)) P :=
    hj.fst.integrable_sq.add hj.snd.integrable_sq
  have hu : Integrable U P := (hs.selectedRewardMoments hm k).1
  have ht : Integrable T P := (integrable_const 1).add hu
  have hZ : Integrable Z P := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hmZ : Measurable[beforeMenu X k] Z := by
    let := beforeMenu X k
    exact hf.norm.pow_const 2
  have he : P[Z | F] = Z :=
    condExp_of_stronglyMeasurable (hs.filtration.le k) hmZ.stronglyMeasurable hZ
  have hle := condExp_mono (m := F) hi ((ht.add hZ).smul c)
    (.of_forall fun x => escapeJump_energy_le D e X κ v₀ L k x)
  have hsum := condExp_add (m := F) ht hZ
  rw [he] at hsum
  have hT := condExp_add (m := F) (integrable_const (1:ℝ)) hu
  rw [condExp_const (hs.filtration.le k)] at hT
  filter_upwards [hle, condExp_smul (μ := P) c (T + Z) F, hsum, hT,
    escape_reward_sq_condExp hs hm k] with x hx h1 h2 h3 h4
  calc
    _ ≤ P[c • (T + Z) | F] x := hx
    _ = c * P[T + Z | F] x := h1
    _ = c * (P[T | F] x + Z x) := congrArg (c * ·) h2
    _ = c * (1 + P[U | F] x + Z x) := by
      change P[T | F] x = 1 + P[U | F] x at h3
      rw [h3]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right h4 _) _) (by unfold c; positivity)

/-- One deterministic constant for every date and almost every
history in the unit ball of an arbitrary sufficient-state center. -/
theorem escapeJump_energy_local (hs : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (e : D.ActiveClass ≃ Classes)
    (L : State →L[ℝ] (ℝ × ℝ)) (p : State)
    (hj : ∀ n, MemLp (escapeJump D e X κ v₀ L n) 2 P)
    (hz : ∀ n, MemLp (escapeState D e X κ v₀ n) 2 P)
    (hf : ∀ n, Measurable[beforeMenu X n] (escapeState D e X κ v₀ n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ᵐ x ∂P, ‖escapeState D e X κ v₀ n x - p‖ < 1 →
      P[fun y => Escape.energy (escapeJump D e X κ v₀ L n y) | hs.filtration n] x ≤ K := by
  refine ⟨4 * ‖L‖^2 * (1 + |M₂| + (1 + ‖p‖)^2), by positivity, ?_⟩
  intro n
  filter_upwards [escapeJump_energy_condExp hs hm e L n (hj n) (hz n) (hf n)] with x hx
  intro hnear
  have hnorm := (norm_le_norm_sub_add (escapeState D e X κ v₀ n x) p).trans
    (add_le_add_left hnear.le ‖p‖)
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add_right (le_abs_self M₂) _) ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm))
    (by positivity))

end CQL.Cycling.Robust
