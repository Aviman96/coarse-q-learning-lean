module

public import CQL.Probability.BonusBounds
public import CQL.Probability.BonusTracking
public import CQL.Probability.JointLimitSet

/-!
# Proposition A.11. Vanishing bonuses in harmonic learning

December 24, physical page 60, lines 2676–2699. Keep the realized bonus
in the drift error. Its absolute value is bounded by the largest bonus on
that date. The ordinary calendar noise alone requires a martingale argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace CQL.Probability.VanishingBonuses

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
variable (v₀ : Valuation S) (b : ℕ → Ω → Valuation D.ActiveClass)

def interpolation (x : Ω) :=
  (retainedMesh D κ).affine (state D X κ v₀ b x)

/-- The extra contribution to the sufficient drift is zero on frequencies
and the actual selected credit on the corresponding statistic. -/
def error (x : Ω) (k : ℕ) : Valuation D.ActiveClass × Valuation D.ActiveClass :=
  (0, fun s => choiceIndicator X k s.val x * credit D X b k x)

/-- Cumulative centered choice and raw reward increments. -/
def noise (x : Ω) (n : ℕ) : Valuation D.ActiveClass × Valuation D.ActiveClass :=
  ∑ k ∈ Finset.range n, commonGain (retainedPrior D κ) k •
    ((fun s : D.ActiveClass => choiceIndicator X k s.val x -
      D.physicalPropensity β (value D X κ v₀ b k x) s.val),
     (fun s : D.ActiveClass => indicatedReward X k s.val x -
      D.physicalRewardMass β (value D X κ v₀ b k x) s.val))

theorem error_tendsto (x : Ω) (hx : Tendsto (fun k => ‖b k x‖) atTop (𝓝 0)) :
    Tendsto (error D X b x) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ?_ hx
  refine .of_forall fun k => ?_
  rw [error,Prod.norm_mk,norm_zero,max_le_iff]
  refine ⟨norm_nonneg _, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s => ?_⟩
  by_cases hs : X.choice k x = s.val
  · simpa only [choiceIndicator, visitIndicator, ite_eq_left hs, one_mul, Real.norm_eq_abs]
      using (credit_bound (D := D) (b := b) (X := X) k x)
  · simp [choiceIndicator, visitIndicator, hs]

/-- Pathwise recursion on the exact retained clock. The auxiliary draws below
are used only to instantiate the algebraic identity for arbitrary sequences.
All conditional expectations concern the original draws. -/
theorem euler (x : Ω) (k : ℕ) :
    let w := fun n => jointToSufficient (state D X κ v₀ b x n)
    let p := noise D X β κ v₀ b x
    w (k+1)-w k = (retainedMesh D κ).step k •
      (sufficientDrift D.reducedTree β (w k) + error D X b x k) + (p (k+1)-p k) := by
  let := D.reducedSupport.nonempty_class
  let Y : Draws Ω A S := { X with potential := fun j _ y => reward X j y + credit D X b j y }
  let w := fun n => jointToSufficient (state D X κ v₀ b x n)
  let p := noise D X β κ v₀ b x
  let u := (fun s => choiceInnovation D Y β κ v₀ s k x,
    fun s => rewardInnovation D Y β κ v₀ s k x)
  let r := ((fun s : D.ActiveClass => choiceIndicator X k s.val x -
      D.physicalPropensity β (value D X κ v₀ b k x) s.val),
     (fun s : D.ActiveClass => indicatedReward X k s.val x -
      D.physicalRewardMass β (value D X κ v₀ b k x) s.val))
  have split : u = error D X b x k + r := by
    refine Prod.ext ?_ ?_
    · funext s
      simp only [u,choiceInnovation,retainedValue,D.propensity_reduce,error,Prod.fst_add,zero_add]
      rfl
    · funext s
      simp only [u,rewardInnovation,retainedValue,D.rewardMass_reduce]
      change choiceIndicator X k s.val x * (reward X k x + credit D X b k x) -
          D.physicalRewardMass β (value D X κ v₀ b k x) s.val =
        choiceIndicator X k s.val x * credit D X b k x +
          (choiceIndicator X k s.val x * reward X k x -
            D.physicalRewardMass β (value D X κ v₀ b k x) s.val)
      ring
  have raw : w (k+1)-w k = commonGain (retainedPrior D κ) k •
      (sufficientDrift D.reducedTree β (w k) + u) :=
    calendarDecomposition D Y β κ v₀ x k
  have inc : p (k+1)-p k = commonGain (retainedPrior D κ) k • r := by
    simp [p,noise,Finset.sum_range_succ,r]
  change w (k+1)-w k = (harmonicMesh (retainedPrior D κ)).step k •
      (sufficientDrift D.reducedTree β (w k) + error D X b x k) + (p (k+1)-p k)
  rw [harmonicMesh_step,inc,raw,split,← add_assoc,smul_add]

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D X β κ v₀ b} {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}

namespace Sampling

theorem noise_converges (h : Sampling D R X P β κ v₀ b) (hm : RewardMoments D R M₂)
    (hb : ∀ k, Measurable[beforeMenu X k] (b k)) :
    ∀ᵐ x ∂P, ∃ l, Tendsto (noise D X β κ v₀ b x) atTop (𝓝 l) := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [h.calendar hb hm _ (priorMass_pos (retainedPrior D κ)).le] with x hx
  choose u hu using fun s : D.ActiveClass => (hx s.val).1.1
  choose v hv using fun s : D.ActiveClass => (hx s.val).2.1
  have hx1 : Tendsto (fun n => (noise D X β κ v₀ b x n).1) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro s
    simpa only [noise, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,commonGain,one_div,div_eq_inv_mul,mul_one] using hu s
  have hx2 : Tendsto (fun n => (noise D X β κ v₀ b x n).2) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro s
    simpa only [noise, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,commonGain,one_div,div_eq_inv_mul,mul_one] using hv s
  exact ⟨(u,v),hx1.prodMk_nhds hx2⟩

/-- A.11 for the full physical pre-menu history of Appendix A. Every
conclusion holds on the same event, for every positive finite horizon. -/
theorem vanishingBonuses (h : Sampling D R X P β κ v₀ b) (hm : RewardMoments D R M₂)
    (hb : ∀ k, Measurable[beforeMenu X k] (b k))
    (hv : ∀ᵐ x ∂P, Tendsto (fun k => ‖b k x‖) atTop (𝓝 0)) :
    ∀ᵐ x ∂P,
      let Z := interpolation D X κ v₀ b x
      let L := subsequentialLimits (state D X κ v₀ b x)
      (∃ B : ℝ, ∀ k, ‖D.restrictValuation (value D X κ v₀ b k x)‖ ≤ B) ∧
      0 < liminf (fun k => minimumCoordinate D.reducedSupport.nonempty_class
        (retainedFrequency D κ X k x)) atTop ∧
      MapsTo Z (Ici 0) (jointStateDomain D.ActiveClass) ∧ TracksAllWindows (jointFlow D.reducedTree β) Z ∧
      realTimeLimits Z = L ∧ L.Nonempty ∧ IsCompact L ∧ IsConnected L ∧ L ⊆ jointStateDomain D.ActiveClass ∧
      (∀ t ≥ 0, jointFlow D.reducedTree β t '' L = L) ∧ InternallyChainTransitive (jointFlow D.reducedTree β) L := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [h.boundedSampling hm hb hv,h.noise_converges hm hb,hv] with x hx hn hbx
  obtain ⟨hB,hf,K,hk,cv,hd,hz⟩ := hx
  obtain ⟨l,hl⟩ := hn
  let M := retainedMesh D κ
  let z := state D X κ v₀ b x
  obtain ⟨ht,track,eqn⟩ := jointTracking M D.reducedTree β z _ _ hl (error_tendsto D X b x hbx)
    (harmonicMesh_step_tendsto (retainedPrior D κ)) (euler D X β κ v₀ b x) hk cv hd hz
  have he := (eventually_ge_atTop (0:ℝ)).mono fun _ hv' => ht hv'
  have limits := jointFlow_compact_limit_properties D.reducedTree β hk hd he
    (M.continuousOn_affine z) track
  rw [eqn] at limits
  exact ⟨hB,hf,fun _ hu => hd (ht hu),track,eqn,limits⟩

/-- A.11 with the learner's observed-prefix filtration of Section 2.2.
Only the past class menus, selected classes and raw rewards may be used. -/
theorem observedVanishingBonuses (h : Sampling D R X P β κ v₀ b) (hm : RewardMoments D R M₂)
    (hb : ∀ k s, Measurable[historyInfo (observed D X) k] (fun x => b k x s))
    (hv : ∀ᵐ x ∂P, Tendsto (fun k => ‖b k x‖) atTop (𝓝 0)) :
    ∀ᵐ x ∂P,
      let Z := interpolation D X κ v₀ b x
      let L := subsequentialLimits (state D X κ v₀ b x)
      (∃ B : ℝ, ∀ k, ‖D.restrictValuation (value D X κ v₀ b k x)‖ ≤ B) ∧
      0 < liminf (fun k => minimumCoordinate D.reducedSupport.nonempty_class
        (retainedFrequency D κ X k x)) atTop ∧
      MapsTo Z (Ici 0) (jointStateDomain D.ActiveClass) ∧ TracksAllWindows (jointFlow D.reducedTree β) Z ∧
      realTimeLimits Z = L ∧ L.Nonempty ∧ IsCompact L ∧ IsConnected L ∧ L ⊆ jointStateDomain D.ActiveClass ∧
      (∀ t ≥ 0, jointFlow D.reducedTree β t '' L = L) ∧ InternallyChainTransitive (jointFlow D.reducedTree β) L :=
  h.vanishingBonuses hm (fun k => by
    let _ : MeasurableSpace Ω := beforeMenu X k
    exact measurable_pi_iff.mpr fun s => (hb k s).mono (observedInfo_le_beforeMenu D X k) le_rfl) hv

end Sampling

end CQL.Probability.VanishingBonuses
