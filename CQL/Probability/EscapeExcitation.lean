module

public import CQL.Probability.EscapeExcitationCalibration
public import CQL.Probability.EscapeExcitationTransport
import Mathlib.Tactic.NormNum

/-!
# Uniform local excitation of the physical projected increment

December 24, E.2(iii), lines 5433 and 5499, using the variation argument
in A.10, lines 2553–2583. A first-moment bound for the first coordinate
is enough here. The increment subtracts the actual current sufficient
state, and conditioning uses the entire physical pre-menu history.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ} {e : D.ActiveClass ≃ Classes}

/-- Any one available incidence gives a lower bound with its own
before-menu probability. The projection L is arbitrary in this lemma. -/
theorem escapeJump_incidence (h : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (L : State →L[ℝ] (ℝ × ℝ)) (k : ℕ)
    (hz : Measurable[beforeMenu X k] (escapeState D e X κ v₀ k))
    (hj : Integrable (fun x => (escapeJump D e X κ v₀ L k x).1) P)
    {w : Finset Classes} (hw : w ∈ support.menus) {i : Classes} (hi : i ∈ w) :
    ∀ᵐ x ∂P, let z := escapeState D e X κ v₀ k x
      mass0 θ.tree w * logit β (z.2/z.1) w i *
        |(L (escapeOutcome i (payoff0 θ.tree w i) - z)).1| ≤
          P[fun y => |(escapeJump D e X κ v₀ L k y).1| | hs.filtration k] x := by
  let c (x : Ω) := (L (escapeState D e X κ v₀ k x)).1
  have hc : Measurable[beforeMenu X k] c := (L.continuous.measurable.comp hz).fst
  have hw' : 0 < rawMenuMass D (escapeMenu D e w) := by
    rw [escapeMenu_mass h, mass0_pos_iff]
    exact hw
  have ht := hs.incidence_abs_lower hm k hw' (mem_escapeMenu hi) hj hc
    (L (escapeOutcome i 0)).1 (L (0, Pi.single i 1)).1 (by
      intro x _ hchoice
      rw [escapeJump, escapeDraw_of_choice k hchoice, escape_first_affine])
  filter_upwards [ht, hs.activeChoices] with x hx hactive
  intro z
  have he : z.2 / z.1 = D.restrictValuation (pathValue X κ v₀ k x) ∘ e.symm :=
    escapeState_values κ v₀ k hactive
  rw [escapeMenu_mass h, escapeMenu_mean h hw hi, escapeMenu_logit _ _ hi] at hx
  rw [he, escape_first_affine]
  exact hx

/-- Two deterministic positive constants work at every date. The
measurability and L² premises are the corresponding process estimates
for this very same unscaled jump and pre-menu state. -/
theorem EscapeBounds.physical_excitation (h : EscapeBounds θ β p)
    (ht : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hz : ∀ k, Measurable[beforeMenu X k] (escapeState D e X κ v₀ k))
    (hj : ∀ k, MemLp (fun x => (escapeJump D e X κ v₀ (θ.escapeMap β p) k x).1) 2 P) :
    ∃ b : ℝ, 0 < b ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k, ∀ᵐ x ∂P, ‖escapeState D e X κ v₀ k x - θ.escapePoint p‖ < δ →
        b ≤ P[fun y => |(escapeJump D e X κ v₀ (θ.escapeMap β p) k y).1| | hs.filtration k] x := by
  obtain ⟨σ, hσ, δ, hδ, hlocal⟩ := h.raw_AB_local
  refine ⟨σ/2, half_pos hσ, δ, hδ, ?_⟩
  intro k
  have hi := (hj k).integrable one_le_two
  have hrow (i : Classes) (hi' : i ∈ ab) := escapeJump_incidence ht hs hm
    (θ.escapeMap β p) k (hz k) hi (w := ab) (by decide) hi'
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
