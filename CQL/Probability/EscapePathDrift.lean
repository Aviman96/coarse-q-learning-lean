module

public import CQL.Probability.EscapePathMoments
public import CQL.Dynamics.SmoothFields

/-!
# Projected pre-menu drift of the physical process

Linearity of the fixed projection is essential. Conditioning uses the
actual filtration of draws and the centered calendar innovations in
the active coordinates. No truncation of realized rewards is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace CQL.Cycling.Robust
open Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [IsProbabilityMeasure P]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
  (e : D.ActiveClass ≃ Classes)

include hs hm

theorem escapeNoise_centered (n : ℕ) :
    P[escapeNoise D e X β κ v₀ n | hs.filtration n] =ᵐ[P] 0 := by
  let Z := escapeNoise D e X β κ v₀ n
  have hZ := (escapeNoise_memLp hs hm e n).integrable one_le_two
  have h1 (i : Classes) : (fun x => (P[Z | (hs.filtration n)] x).1 i) =ᵐ[P] 0 := by
    let L : State →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Valuation Classes) (Valuation Classes))
    exact (L.comp_condExp_comm (m := (hs.filtration n)) hZ).trans
      (hs.choiceInnovation_moments n (e.symm i)).2.2.1
  have h2 (i : Classes) : (fun x => (P[Z | (hs.filtration n)] x).2 i) =ᵐ[P] 0 := by
    let L : State →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Valuation Classes) (Valuation Classes))
    exact (L.comp_condExp_comm (m := (hs.filtration n)) hZ).trans
      (hs.rewardInnovation_moments hm n (e.symm i)).2.2.1
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with x hx hy
  exact Prod.ext (funext hx) (funext hy)

omit hs hm [IsProbabilityMeasure P] [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem escapeState_drift (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
    (v₀ : Valuation S) (n : ℕ) (x : Ω) (T : ReducedTree Classes) :
    sufficientDrift T β (escapeState D e X κ v₀ n x) =
      (propensity T β (retainedValue D X κ v₀ n x ∘ e.symm),
       rewardMass T β (retainedValue D X κ v₀ n x ∘ e.symm)) - escapeState D e X κ v₀ n x := by
  let := D.reducedSupport.nonempty_class
  have hp : (retainedFrequency D κ X n x ∘ e.symm) ∈ positiveFrequencyDomain Classes :=
    mem_positiveFrequencyDomain.mpr fun s =>
      div_pos (prior_add_visitsBefore_pos κ _ _ _) (priorMass_add_time_pos _ _)
  exact sufficientDrift_at_weightedValuation T β _ hp

variable {e}

theorem escapeJump_drift {θ : Θ} (ht : TableRelabel D.reducedTree θ.tree e)
    (L : State →L[ℝ] (ℝ × ℝ)) (n : ℕ) :
    P[escapeJump D e X κ v₀ L n | hs.filtration n] =ᵐ[P]
      fun x => L (sufficientDrift θ.tree β (escapeState D e X κ v₀ n x)) := by
  let Z := escapeState D e X κ v₀ n
  let R := escapeDraw D e X n - Z
  let U := escapeNoise D e X β κ v₀ n
  let V := fun x => retainedValue D X κ v₀ n x ∘ e.symm
  let A := fun x => sufficientDrift θ.tree β (Z x)
  have hi : Integrable R P :=
    ((escapeDraw_memLp hs hm e n).sub (escapeState_memLp hs hm e n)).integrable one_le_two
  have hn : Integrable U P := (escapeNoise_memLp hs hm e n).integrable one_le_two
  have he : R - U = A := by
    funext x
    dsimp only [R, U, Z, A, Pi.sub_apply]
    rw [escapeState_drift, escapeDraw_eq ht X β κ v₀, ← θ.propensity_eq, ← θ.rewardMass_eq]
    exact sub_right_comm _ _ _ |>.trans (by rw [add_sub_cancel_right])
  have ha : Integrable A P := he ▸ hi.sub hn
  have hv : Measurable[(hs.filtration n)] V :=
    ((TableRelabel.state_continuous e).measurable.comp (hs.jointState_measurable n)).fst
  have hmA : Measurable[(hs.filtration n)] A := by
    have hz : Measurable[(hs.filtration n)] Z := escapeState_measurable hs e n
    dsimp only [A, Z]
    simp_rw [escapeState_drift]
    exact (((contDiff_propensity θ.tree β).continuous.measurable.comp hv).prodMk
      ((contDiff_rewardMass θ.tree β).continuous.measurable.comp hv)).sub hz
  have hu := condExp_sub hi hn (hs.filtration n)
  rw [he, condExp_of_stronglyMeasurable (hs.filtration.le _) hmA.stronglyMeasurable ha] at hu
  have hc : P[U | (hs.filtration n)] =ᵐ[P] 0 := escapeNoise_centered hs hm e n
  apply (L.comp_condExp_comm (m := (hs.filtration n)) hi).symm.trans
  filter_upwards [hu, hc] with x hx hx'
  change A x = P[R | (hs.filtration n)] x - P[U | (hs.filtration n)] x at hx
  rw [hx', Pi.zero_apply, sub_zero] at hx
  exact congrArg L hx.symm

end CQL.Cycling.Robust
