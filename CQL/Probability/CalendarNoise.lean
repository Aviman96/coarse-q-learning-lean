module

public import CQL.Probability.CalendarReward
public import CQL.Probability.CalendarSums
public import CQL.Probability.PersistentSampling

/-! The two innovations from (A.11), Appendix A.5, PDF pp. 50–51.
The squared energy sums over both retained coordinate blocks, keeping the
source's bound independent of the number of classes. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace CQL.Probability

private theorem centered_moments {Ω : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y m : Ω → ℝ} (hF : F ≤ mΩ)
    (hY : MemLp Y 2 P) (hm : Measurable[F] m) (he : P[Y | F] =ᵐ[P] m) :
    MemLp (Y - m) 2 P ∧ (P[Y - m | F] =ᵐ[P] 0) ∧ P[(Y - m)^2 | F] ≤ᵐ[P] P[Y^2 | F] := by
  have hmi := ((hY.condExp one_le_two).ae_eq he).integrable one_le_two
  refine ⟨hY.sub ((hY.condExp one_le_two).ae_eq he), ?_, ?_⟩
  · have hes := condExp_sub (m := F) (hY.integrable one_le_two) hmi
    rw [condExp_of_stronglyMeasurable hF hm.stronglyMeasurable hmi] at hes
    filter_upwards [hes, he] with x hx hm'
    change P[Y-m | F] x = P[Y | F] x - m x at hx
    simp [hx,hm']
  · have hv : P[(Y - m)^2 | F] =ᵐ[P] Var[Y; P | F] := by
      apply condExp_congr_ae
      filter_upwards [he] with x hx
      change (Y x-m x)^2 = (Y x-P[Y | F] x)^2
      rw [hx]
    exact hv.le.trans (condVar_ae_le_condExp_sq hF hY)

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def retainedValue (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S)
    (v₀ : Valuation S) (k : ℕ) (x : Ω) : Valuation D.ActiveClass :=
  D.restrictValuation (pathValue X κ v₀ k x)

def choiceInnovation (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
    (κ : Prior S) (v₀ : Valuation S) (s : D.ActiveClass) (k : ℕ) (x : Ω) : ℝ :=
  choiceIndicator X k s.val x - propensity D.reducedTree β (retainedValue D X κ v₀ k x) s

def rewardInnovation (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
    (κ : Prior S) (v₀ : Valuation S) (s : D.ActiveClass) (k : ℕ) (x : Ω) : ℝ :=
  indicatedReward X k s.val x - rewardMass D.reducedTree β (retainedValue D X κ v₀ k x) s

def calendarEnergy (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
    (κ : Prior S) (v₀ : Valuation S) (k : ℕ) (x : Ω) : ℝ :=
  ∑ s : D.ActiveClass, ((choiceInnovation D X β κ v₀ s k x)^2 + (rewardInnovation D X β κ v₀ s k x)^2)

private theorem ObjectiveSampling.indicator_known (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) (s : S) :
    Measurable[h.filtration (k+1)] (choiceIndicator X k s) := by
  let := h.classDiscrete
  exact Measurable.ite ((historyInfo_eval (physical X) (Nat.lt_succ_self k)).snd.fst
    (measurableSet_singleton s)) measurable_const measurable_const

private theorem ObjectiveSampling.rewardMass_known (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) (s : S) :
    Measurable[h.filtration k] (fun x => D.physicalRewardMass β (pathValue X κ v₀ k x) s) := by
  let := h.classDiscrete
  have hv := ((measurable_valueAtHistory κ v₀ k).comp (comap_measurable (past (observed D X) k))).mono
    (observedInfo_le_beforeMenu D X k) le_rfl
  simp only [Function.comp_def, valueAtHistory_past] at hv
  exact Finset.measurable_fun_sum _ fun p _ =>
    (measurable_const.mul ((measurable_logit β _ s).comp hv)).mul measurable_const

variable [IsProbabilityMeasure P] (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
include h

theorem ObjectiveSampling.choiceInnovation_moments (k : ℕ) (s : D.ActiveClass) :
    let u := choiceInnovation D X β κ v₀ s k
    Measurable[h.filtration (k+1)] u ∧ MemLp u 2 P ∧ (P[u | h.filtration k] =ᵐ[P] 0) ∧
      P[u^2 | h.filtration k] ≤ᵐ[P] P[(choiceIndicator X k s.val)^2 | h.filtration k] := by
  let I := choiceIndicator X k s.val
  let m := choicePropensity D X β κ v₀ k s.val
  dsimp only
  have e : choiceInnovation D X β κ v₀ s k = I - m :=
    funext fun x => by simp only [choiceInnovation, retainedValue, D.propensity_reduce]; rfl
  rw [e]
  have hi := h.indicator_known k s.val
  have hL : MemLp I 2 P := MemLp.of_bound ((hi.mono (h.filtration.le _) le_rfl).aestronglyMeasurable) 1
    (.of_forall fun x => by unfold I choiceIndicator visitIndicator; split <;> norm_num)
  have hme := h.propensity_measurable k s.val
  exact ⟨hi.sub (hme.mono (h.filtration.mono (Nat.le_succ k)) le_rfl),
    centered_moments (h.filtration.le k) hL hme (h.indicator_condExp k s.val)⟩

include hm in
theorem ObjectiveSampling.rewardInnovation_moments (k : ℕ) (s : D.ActiveClass) :
    let u := rewardInnovation D X β κ v₀ s k
    Measurable[h.filtration (k+1)] u ∧ MemLp u 2 P ∧ (P[u | h.filtration k] =ᵐ[P] 0) ∧
      P[u^2 | h.filtration k] ≤ᵐ[P] P[(indicatedReward X k s.val)^2 | h.filtration k] := by
  let Y := indicatedReward X k s.val
  let m := fun x => D.physicalRewardMass β (pathValue X κ v₀ k x) s.val
  dsimp only
  have e : rewardInnovation D X β κ v₀ s k = Y - m :=
    funext fun x => by simp only [rewardInnovation, retainedValue, D.rewardMass_reduce]; rfl
  rw [e]
  have hY := (h.indicator_known k s.val).mul (rewardKnownNext X k)
  have hme := h.rewardMass_known k s.val
  exact ⟨hY.sub (hme.mono (h.filtration.mono (Nat.le_succ k)) le_rfl),
    centered_moments (h.filtration.le k) (h.indicatedReward_memLp hm k s.val) hme (h.indicatedReward_condExp hm k s.val)⟩

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] [MeasurableSpace A] [MeasurableSpace S] [IsProbabilityMeasure P] h in
private theorem condExp_energy {ι : Type*} [Fintype ι] {F : MeasurableSpace Ω}
    {f g : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) (hg : ∀ i, Integrable (g i) P) :
    P[fun x => ∑ i, (f i x + g i x) | F] =ᵐ[P] fun x => ∑ i, (P[f i | F] x + P[g i | F] x) := by
  have eqn : (fun x => ∑ i, (f i x + g i x)) = ∑ i, (f i + g i) :=
    funext fun x => by simp
  rw [eqn]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ => (hf i).add (hg i)) F,
    ae_all_iff.mpr (fun i => condExp_add (m := F) (hf i) (hg i))] with x hx hfg
  simpa [Finset.sum_apply, hfg] using hx

include hm in
/-- The complete paired innovations have conditional squared Euclidean energy at most 1 + M₂. -/
theorem ObjectiveSampling.calendarEnergy_bound (k : ℕ) :
    Integrable (calendarEnergy D X β κ v₀ k) P ∧
    ∀ᵐ x ∂P, P[calendarEnergy D X β κ v₀ k | h.filtration k] x ≤ 1+M₂ := by
  let I (s : D.ActiveClass) := choiceIndicator X k s.val
  let Y (s : D.ActiveClass) := indicatedReward X k s.val
  let U (s : D.ActiveClass) := choiceInnovation D X β κ v₀ s k
  let V (s : D.ActiveClass) := rewardInnovation D X β κ v₀ s k
  let F := h.filtration k
  let _ : MeasurableSpace Ω := mΩ
  have iI (s : D.ActiveClass) : Integrable ((I s)^2) P := by
    apply (MemLp.of_bound (p := 2) ((h.indicator_known k s.val).mono (h.filtration.le _) le_rfl).aestronglyMeasurable 1 ?_).integrable_sq
    exact .of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num
  have iY (s : D.ActiveClass) : Integrable ((Y s)^2) P := (h.indicatedReward_memLp hm k _).integrable_sq
  have iU (s : D.ActiveClass) : Integrable ((U s)^2) P := (h.choiceInnovation_moments k s).2.1.integrable_sq
  have iV (s : D.ActiveClass) : Integrable ((V s)^2) P := (h.rewardInnovation_moments hm k s).2.1.integrable_sq
  have raw : (fun x => ∑ s, (((I s)^2) x + ((Y s)^2) x)) =ᵐ[P] fun x => 1 + reward X k x ^ 2 := by
    filter_upwards [h.activeChoices] with x hx
    let j : D.ActiveClass := ⟨X.choice k x,hx k⟩
    rw [Finset.sum_eq_single j]
    · simp [I,Y,j,indicatedReward,choiceIndicator,visitIndicator]
    · intro s _ hsj
      have hn : X.choice k x ≠ s.val := fun he => hsj (Subtype.ext he.symm)
      simp [I,Y,indicatedReward,choiceIndicator,visitIndicator,hn]
    · simp
  have R2 := h.selectedRewardMoments hm k
  have hrle : P[fun x => reward X k x ^ 2 | F] ≤ᵐ[P] fun _ => M₂ := by
    have hmono := condExp_mono (m := F) integrable_condExp (integrable_const M₂) R2.2.2
    rw [condExp_const (h.filtration.le k)] at hmono
    exact (condExp_condExp_of_le (beforeMenu_le_beforeReward X k) (h.beforeReward_le k)).symm.le.trans hmono
  have rawCond := condExp_congr_ae (m := F) raw
  have hplus := condExp_add (m := F) (μ := P) (integrable_const (1:ℝ)) R2.1
  rw [condExp_const (h.filtration.le k)] at hplus
  refine ⟨integrable_finsetSum _ (fun s _ => (iU s).add (iV s)), ?_⟩
  filter_upwards [condExp_energy (F := F) iU iV, condExp_energy (F := F) iI iY,
    ae_all_iff.mpr (fun s => (h.choiceInnovation_moments k s).2.2.2),
    ae_all_iff.mpr (fun s => (h.rewardInnovation_moments hm k s).2.2.2),
    rawCond, hplus, hrle] with x hc hr hI hY hraw hp hb
  calc
    _ = ∑ s, (P[(U s)^2 | F] x + P[(V s)^2 | F] x) := hc
    _ ≤ ∑ s, (P[(I s)^2 | F] x + P[(Y s)^2 | F] x) :=
      Finset.sum_le_sum fun s _ => add_le_add (hI s) (hY s)
    _ = _ := hr.symm.trans (hraw.trans hp)
    _ ≤ _ := add_le_add le_rfl hb

end CQL.Probability
