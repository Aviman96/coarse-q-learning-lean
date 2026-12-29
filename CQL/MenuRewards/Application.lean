module

public import CQL.MenuRewards.Fields
public import CQL.MenuRewards.History
public import CQL.Probability.ObservedMoments
public import CQL.Probability.JointLimitSet

/-!
# Menu-dependent primitive rewards and the harmonic mean field

The available-pair hypotheses enter only through the integrals of their
laws. The history experiment, reduction, clock and state all keep the
learner's class labels. The realized path follows the joint field.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
namespace CQL.MenuRewards.Data
open Probability

variable {A S : Type*} [DecidableEq A] [Fintype A] [DecidableEq S] (D : Data A S)

theorem original_mass (w : Finset S) :
    rawMenuMass D.model w = D.probabilityOf w := by
  rw [rawMenuMass,probabilityOf,Finset.sum_filter,Finset.sum_filter]
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q h
    simp [show D.model.mass q = 0 from h]
  · rw [D.menu_eq,show D.model.mass (liftMenu p) = D.mass p from D.weight_lift p]

theorem original_payoff (w : Finset S) (s : S) :
    rawMean D.model w s = D.payoff w s := by
  rw [rawMean,payoff,D.original_mass,Finset.sum_filter,Finset.sum_filter]
  refine congrArg (· / _) ?_
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q h
    simp [show D.model.mass q = 0 from h]
  · rw [D.menu_eq,D.representative_mean,show D.model.mass (liftMenu p) = D.mass p
      from D.weight_lift p]

/-- For each observed incidence the entire reward distribution is a fixed
mixture. The physical-menu weights are unaffected by the class logit. -/
theorem original_mixture (w : Finset S) (s : S) :
    mixture D.model D.rewards w s =
      ∑ p : PhysicalMenu A with p.val.image D.label = w,
        ENNReal.ofReal (D.mass p / D.probabilityOf w) •
          ∑ a ∈ representatives D.label p s,
            ENNReal.ofReal (1 / ((representatives D.label p s).card : ℝ)) • D.law p a := by
  rw [mixture,D.original_mass,Finset.sum_filter,Finset.sum_filter]
  refine (D.sum_lift _ ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · intro q h
    simp [show D.model.mass q = 0 from h]
  · rw [D.menu_eq,D.sum_row,show D.model.mass (liftMenu p) = D.mass p from D.weight_lift p]
    have he (a : A) (ha : a ∈ representatives D.label p s) :
        ENNReal.ofReal (D.model.implementation.weight (liftMenu p) s (p,a)) •
          D.rewards.law (p,a) =
        ENNReal.ofReal (1 / ((representatives D.label p s).card : ℝ)) • D.law p a := by
      rw [D.uniform p s ha,D.rewards_eq p (Finset.mem_filter.mp ha).1]
    rw [Finset.sum_congr rfl he]

variable {M₂ : ℝ}
  (hi : ∀ (p : PhysicalMenu A) a, a ∈ p.val → Integrable (fun r : ℝ => r^2) (D.law p a))
  (hm : ∀ (p : PhysicalMenu A) a, a ∈ p.val → (∫ r : ℝ, r^2 ∂D.law p a) ≤ M₂)

include hi hm in
theorem mixture_mean (w : Finset S) (s : S) :
    (∫ r : ℝ, r ∂mixture D.model D.rewards w s) = D.payoff w s := by
  rw [integral_mixture_id D.model D.rewards (D.moments hi hm),D.original_payoff]

variable [Fintype S]

/-- At time n, only prior counts of the original labels of positive
availability appear in the time change. -/
theorem clock (κ : Prior S) (n : ℕ) :
    (retainedMesh D.model κ).time n =
      ∑ j ∈ Finset.range n, 1 / ((∑ s : D.model.ActiveClass, κ.val s.val) + j + 1) :=
  rfl

/-- State computed directly from the actual class and reward sequence.
The menu does not refine the class index for a visit or for an update. -/
def grid (κ : Prior S) (v₀ : Valuation S) (y : ℕ → Observation S) (n : ℕ) :
    Valuation D.model.ActiveClass × Valuation D.model.ActiveClass :=
  let c := fun j => (y j).2.1
  (D.model.restrictValuation (learningValuation κ v₀ c (fun j => (y j).2.2) n),
    fun s => (κ.val s.val + visitsBefore c n s.val) /
      ((∑ i : D.model.ActiveClass, κ.val i.val) + n))

theorem grid_observed {Ω : Type*} (X : Draws Ω (Arm A) S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) :
    D.grid κ v₀ (fun k => observed D.model X k x) = jointObservationState D.model X κ v₀ x :=
  rfl

variable [MeasurableSpace S] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {Y : ℕ → Ω → Observation S}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

/-- Condition on precisely the past and the revealed incidence at date k.
No independence between counterfactual payoffs is needed. -/
theorem reward_law [MeasurableSingletonClass S] (h : D.Conditional Y P β κ v₀) (k : ℕ) :
    HasStepLaw P (historyInfo Y k ⊔ information (fun x => ((Y k x).1,(Y k x).2.1)))
      (fun x => (Y k x).2.2) (fun x => mixture D.model D.rewards (Y k x).1 (Y k x).2.1) := by
  let V (x : Ω) := valueAtHistory κ v₀ (past Y k x)
  let g (z : Observation S) := (z.1,z.2.1)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst
  have ht := h.step k
  simp only [D.experiment_eq] at ht
  apply HasStepLaw.givenFinite (J := fun x => g (Y k x))
    (W := fun x => (reducedStep D.model D.rewards β (V x)).map g)
    (K := fun i _ => mixture D.model D.rewards i.1 i.2)
    (measurable_past h.measurable k).comap_le (hg.comp (h.measurable k))
    (ht.map hg) (fun _ _ _ => measurable_const)
  intro i B hB H hH
  let C := ({i.1} : Set (Finset S)) ×ˢ (({i.2} : Set S) ×ˢ B)
  have hC : MeasurableSet C := (measurableSet_singleton i.1).prod ((measurableSet_singleton i.2).prod hB)
  have he : (H ∩ (fun x => g (Y k x)) ⁻¹' {i}) ∩ (fun x => (Y k x).2.2) ⁻¹' B = H ∩ Y k ⁻¹' C := by
    ext x
    simp [C,g,Prod.ext_iff,and_assoc]
  rw [he, (ht C hC).2 H hH]
  simp only [C, reducedStep_menu_choice_reward D.model D.rewards _ _ _ _ hB, g,
    reducedStep_pair_weight, V]

include hi hm in
theorem conditional_feedback [MeasurableSingletonClass S] [IsProbabilityMeasure P]
    (h : D.Conditional Y P β κ v₀) (k : ℕ) :
    let H := historyInfo Y k ⊔ information (fun x => ((Y k x).1,(Y k x).2.1))
    (P[fun x => (Y k x).2.2 | H] =ᵐ[P] fun x => D.payoff (Y k x).1 (Y k x).2.1) ∧
    ∀ᵐ x ∂P, P[fun y => (Y k y).2.2 ^ 2 | H] x ≤ M₂ := by
  let J (x : Ω) := ((Y k x).1,(Y k x).2.1)
  let H := historyInfo Y k ⊔ information J
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := sup_le (measurable_past h.measurable k).comap_le
    ((h.measurable k).fst.prodMk (h.measurable k).snd.fst).comap_le
  have hJ : Measurable[H] J := (comap_measurable J).mono le_sup_right le_rfl
  have hR := D.reward_law h k
  have hM := D.moments hi hm
  have he := (hR.finiteConditionalIntegral (J := J)
    (ν := fun i => mixture D.model D.rewards i.1 i.2) hH (h.measurable k).snd.snd hJ
    (fun r => r) measurable_id
    (fun i => integrable_mixture _ _ (hM.integrable D.model D.rewards) i.1 i.2)).2
  have hs := (hR.finiteConditionalIntegral (J := J)
    (ν := fun i => mixture D.model D.rewards i.1 i.2) hH (h.measurable k).snd.snd hJ
    (fun r => r^2) (by fun_prop)
    (fun i => integrable_mixture _ _ hM.squareIntegrable i.1 i.2)).2
  constructor
  · simpa only [D.mixture_mean hi hm] using he
  · filter_upwards [hs] with x hx
    change P[fun y => (Y k y).2.2 ^ 2 | H] x ≤ M₂
    rw [hx]
    have hzero : 0 ≤ M₂ := by
      obtain ⟨p,_⟩ := D.exists_supported
      obtain ⟨a,ha⟩ := p.property
      exact (integral_nonneg (μ := D.law p a) fun r : ℝ => sq_nonneg r).trans (hm p a ha)
    rcases (rawMenuMass_nonneg D.model (J x).1).eq_or_lt with hz | hp
    · simpa [mixture_eq_zero_of_zero_mass _ _ hz.symm] using hzero
    by_cases ha : (J x).2 ∈ (J x).1
    · exact integral_mixture_sq_le _ _ hM hp ha
    · simpa [mixture_eq_zero_of_notMem _ _ ha] using hzero

/-- Main Proposition 1 on the observed path, with the original class
indices. All statements use the same path and harmonic clock. -/
def Approximates (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) (y : ℕ → Observation S) : Prop :=
  let z := D.grid κ v₀ y
  let Z := (retainedMesh D.model κ).affine z
  let K := subsequentialLimits z
  (∀ n, (y n).2.1 ∈ D.model.activeLabels) ∧
  (∃ B : ℝ, ∀ n, ‖(z n).1‖ ≤ B) ∧
  0 < liminf (fun n => minimumCoordinate D.model.reducedSupport.nonempty_class (z n).2) atTop ∧
  MapsTo Z (Ici 0) (jointStateDomain D.model.ActiveClass) ∧
  TracksAllWindows (jointFlow D.model.reducedTree β) Z ∧
  realTimeLimits Z = K ∧ K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧
  K ⊆ jointStateDomain D.model.ActiveClass ∧
  (∀ t ≥ 0, jointFlow D.model.reducedTree β t '' K = K) ∧
  InternallyChainTransitive (jointFlow D.model.reducedTree β) K

include hi hm in
/-- The probability space and any unobserved random variables are arbitrary.
It suffices that the conditional law of the next observation is the physical
experiment with the actual harmonic valuation. -/
theorem conditional_approximation [MeasurableSingletonClass S] [IsProbabilityMeasure P]
    (h : D.Conditional Y P β κ v₀) :
    ∀ᵐ x ∂P, D.Approximates β κ v₀ (fun k => Y k x) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  obtain ⟨X,hX,hY⟩ := D.realize β κ v₀
  apply h.transfer hY (p := D.Approximates β κ v₀)
  filter_upwards [hX.activeChoices,hX.continuousTimeApproximation (D.moments hi hm)] with x hc ha
  exact ⟨hc,ha⟩

variable [MeasurableSpace A] [IsProbabilityMeasure P] {X : Draws Ω (Arm A) S}

include hi hm in
theorem feedback (h : ObjectiveSampling D.model D.rewards X P β κ v₀) (k : ℕ) :
    let Y := observed D.model X
    let H := historyInfo Y k ⊔ information (fun x => ((Y k x).1,(Y k x).2.1))
    (P[reward X k | H] =ᵐ[P] fun x => D.payoff (Y k x).1 (Y k x).2.1) ∧
    ∀ᵐ x ∂P, P[fun y => reward X k y ^ 2 | H] x ≤ M₂ := by
  simpa only [D.original_payoff] using h.observedConditionalMoments (D.moments hi hm) k

include hi hm in
theorem approximation (h : ObjectiveSampling D.model D.rewards X P β κ v₀) :
    ∀ᵐ x ∂P,
      let z := jointObservationState D.model X κ v₀ x
      let Z := jointInterpolation D.model X κ v₀ x
      let K := subsequentialLimits z
      (∃ B : ℝ, ∀ n, ‖D.model.restrictValuation (pathValue X κ v₀ n x)‖ ≤ B) ∧
      0 < liminf (fun n => minimumCoordinate D.model.reducedSupport.nonempty_class
        (retainedFrequency D.model κ X n x)) atTop ∧
      MapsTo Z (Ici 0) (jointStateDomain D.model.ActiveClass) ∧
      TracksAllWindows (jointFlow D.model.reducedTree β) Z ∧
      realTimeLimits Z = K ∧ K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧
      K ⊆ jointStateDomain D.model.ActiveClass ∧
      (∀ t ≥ 0, jointFlow D.model.reducedTree β t '' K = K) ∧
      InternallyChainTransitive (jointFlow D.model.reducedTree β) K :=
  h.continuousTimeApproximation (D.moments hi hm)

end CQL.MenuRewards.Data
