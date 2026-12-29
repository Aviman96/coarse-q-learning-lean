module

public import CQL.Probability.CalendarEuler
public import CQL.Probability.MaximalSums

/-!
# Conditional control of all future harmonic innovations

December 24, Proposition A.10, physical pp. 57–58, lines 2529–2549.
The pre-menu filtration is the physical history strictly before the first
summand. Both coordinate blocks use the gain of the retained process.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace CQL.Probability

variable {I : Type*} [Fintype I]

/-- Squared Euclidean norm of the two blocks in sufficient coordinates. -/
def pairedEnergy (z : Valuation I × Valuation I) : ℝ :=
  ∑ i, (z.1 i ^ 2 + z.2 i ^ 2)

theorem norm_le_of_pairedEnergy_le {z : Valuation I × Valuation I} {ε : ℝ}
    (hε : 0 ≤ ε) (hz : pairedEnergy z ≤ ε ^ 2) : ‖z‖ ≤ ε := by
  have hs (i : I) : z.1 i ^ 2 + z.2 i ^ 2 ≤ pairedEnergy z :=
    Finset.single_le_sum (f := fun s => z.1 s ^ 2 + z.2 s ^ 2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  have he {t : ℝ} (ht : t ^ 2 ≤ ε ^ 2) : ‖t‖ ≤ ε := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hε] using sq_le_sq.mp ht
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hε, pi_norm_le_iff_of_nonneg hε]
  exact ⟨fun i => he ((le_add_of_nonneg_right (sq_nonneg _)).trans ((hs i).trans hz)),
    fun i => he ((le_add_of_nonneg_left (sq_nonneg _)).trans ((hs i).trans hz))⟩

theorem summable_commonGain_sq [Nonempty I] (κ : Prior I) :
    Summable (fun k => commonGain κ k ^ 2) := by
  simpa only [commonGain, div_pow, one_pow] using
    summable_visitGain_sq (priorMass κ) (priorMass_pos κ)

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include h hm

/-- The actual weighted prefix through date `n-1` is known before menu `n`. -/
theorem ObjectiveSampling.cumulativeInnovation_measurable (n : ℕ) :
    Measurable[beforeMenu X n] (fun x => cumulativeInnovation D X β κ v₀ x n) := by
  let γ := commonGain (retainedPrior D κ)
  refine Measurable.prodMk (f := fun x => (cumulativeInnovation D X β κ v₀ x n).1)
    (g := fun x => (cumulativeInnovation D X β κ v₀ x n).2) ?_ ?_ <;>
    refine @Measurable.of_eval Ω D.ActiveClass (fun _ => ℝ) (beforeMenu X n) _ _ (fun i => ?_)
  · have he : (fun x => (cumulativeInnovation D X β κ v₀ x n).1 i) =
        chronologicalSum (fun k x => γ k * choiceInnovation D X β κ v₀ i k x) n := by
      funext x
      simp only [cumulativeInnovation, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, chronologicalSum, γ]
    rw [he]
    exact (((h.calendarMartingales hm).1 i).1.stronglyMeasurable n).measurable
  · have he : (fun x => (cumulativeInnovation D X β κ v₀ x n).2 i) =
        chronologicalSum (fun k x => γ k * rewardInnovation D X β κ v₀ i k x) n := by
      funext x
      simp only [cumulativeInnovation, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, chronologicalSum, γ]
    rw [he]
    exact (((h.calendarMartingales hm).1 i).2.stronglyMeasurable n).measurable

/-- Eventwise form of A.10 with the dimension-free bound from A.5. The upper
date `l` is exclusive, so its first nonempty prefix has `l = n+1`. -/
theorem ObjectiveSampling.cumulativeInnovation_energy_tail_le (n : ℕ)
    {E : Set Ω} (hE : MeasurableSet[beforeMenu X n] E) {ε : ℝ} (hε : 0 < ε) :
    let p := cumulativeInnovation D X β κ v₀
    P.real (E ∩ {x | ∃ l ≥ n, ε ^ 2 < pairedEnergy (p x l - p x n)}) ≤
      P.real E * ((1+M₂) / ε ^ 2 * ∑' j, commonGain (retainedPrior D κ) (n+j) ^ 2) := by
  let := D.reducedSupport.nonempty_class
  let u : D.ActiveClass ⊕ D.ActiveClass → ℕ → Ω → ℝ :=
    Sum.elim (choiceInnovation D X β κ v₀) (rewardInnovation D X β κ v₀)
  have hu (i : D.ActiveClass ⊕ D.ActiveClass) (k : ℕ) :
      Measurable[h.filtration (k+1)] (u i k) ∧ MemLp (u i k) 2 P ∧
        (P[u i k | h.filtration k] =ᵐ[P] 0) := by
    cases i with
    | inl s =>
      obtain ⟨ha,hb,hc,_⟩ := h.choiceInnovation_moments k s
      exact ⟨ha,hb,hc⟩
    | inr s =>
      obtain ⟨ha,hb,hc,_⟩ := h.rewardInnovation_moments hm k s
      exact ⟨ha,hb,hc⟩
  have hb (k : ℕ) :
      ∀ᵐ x ∂P, P[fun y => ∑ i, u i k y ^ 2 | h.filtration k] x ≤ 1 + M₂ := by
    have he : (fun y => ∑ i, u i k y ^ 2) = calendarEnergy D X β κ v₀ k := by
      funext y
      simp only [u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, calendarEnergy,
        Finset.sum_add_distrib]
    rw [he]
    exact (h.calendarEnergy_bound hm k).2
  have ht := chronologicalSum_energy_tail hu hb (summable_commonGain_sq (retainedPrior D κ))
    n hE (sq_pos_of_pos hε)
  simpa only [pairedEnergy, cumulativeInnovation, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum,
    Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
    chronologicalSum, u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib] using ht

/-- The bound on a strict crossing in the product sup norm, on any event E
known before the starting date's menu. -/
theorem ObjectiveSampling.cumulativeInnovation_tail_le (n : ℕ)
    {E : Set Ω} (hE : MeasurableSet[beforeMenu X n] E) {ε : ℝ} (hε : 0 < ε) :
    let p := cumulativeInnovation D X β κ v₀
    P.real (E ∩ {x | ∃ l ≥ n, ε < ‖p x l - p x n‖}) ≤
      P.real E * ((1+M₂) / ε ^ 2 * ∑' j, commonGain (retainedPrior D κ) (n+j) ^ 2) := by
  refine (measureReal_mono ?_).trans (h.cumulativeInnovation_energy_tail_le hm n hE hε)
  rintro x ⟨hx,l,hl,hcross⟩
  exact ⟨hx,l,hl,lt_of_not_ge fun hz => hcross.not_ge (norm_le_of_pairedEnergy_le hε.le hz)⟩

private theorem ObjectiveSampling.crossing_measurable (n : ℕ)
    {φ : Valuation D.ActiveClass × Valuation D.ActiveClass → ℝ} (hφ : Measurable φ)
    (r : ℝ) :
    let p := cumulativeInnovation D X β κ v₀
    MeasurableSet {x | ∃ l ≥ n, r < φ (p x l - p x n)} := by
  have hp (l : ℕ) : Measurable (fun x => cumulativeInnovation D X β κ v₀ x l) :=
    (h.cumulativeInnovation_measurable hm l).mono (h.filtration.le l) le_rfl
  dsimp only
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun l => ?_
  by_cases hl : n ≤ l
  · simp only [ge_iff_le, hl, true_and]
    exact measurableSet_lt measurable_const (hφ.comp ((hp l).sub (hp n)))
  · simp [hl]

/-- The conditional maximal inequality on physical p. 58, with the squared
Euclidean norm of the sufficient-statistic pair and the infinite future supremum
expressed as a strict crossing. -/
theorem ObjectiveSampling.cumulativeInnovation_energy_tail_condExp_le (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    let p := cumulativeInnovation D X β κ v₀
    let B := {x | ∃ l ≥ n, ε ^ 2 < pairedEnergy (p x l - p x n)}
    P[B.indicator (fun _ => (1 : ℝ)) | beforeMenu X n] ≤ᵐ[P]
      fun _ => (1+M₂) / ε ^ 2 * ∑' j, commonGain (retainedPrior D κ) (n+j) ^ 2 := by
  have hc : Continuous (pairedEnergy (I := D.ActiveClass)) := by
    unfold pairedEnergy
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_fst).pow 2).add
        (((continuous_apply i).comp continuous_snd).pow 2)
  exact (condExp_indicator_le_iff_inter (h.filtration.le n)
    (h.crossing_measurable hm n hc.measurable (ε ^ 2))).mpr
      fun _ hE => h.cumulativeInnovation_energy_tail_le hm n hE hε

/-- Conditional maximal inequality in the product sup norm used by the flows. -/
theorem ObjectiveSampling.cumulativeInnovation_tail_condExp_le (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    let p := cumulativeInnovation D X β κ v₀
    let B := {x | ∃ l ≥ n, ε < ‖p x l - p x n‖}
    P[B.indicator (fun _ => (1 : ℝ)) | beforeMenu X n] ≤ᵐ[P]
      fun _ => (1+M₂) / ε ^ 2 * ∑' j, commonGain (retainedPrior D κ) (n+j) ^ 2 := by
  exact (condExp_indicator_le_iff_inter (h.filtration.le n)
    (h.crossing_measurable hm n continuous_norm.measurable ε)).mpr
      fun _ hE => h.cumulativeInnovation_tail_le hm n hE hε

/-- One deterministic starting threshold works for all subsequent dates and
all events in the respective pre-menu sigma algebras. -/
theorem ObjectiveSampling.cumulativeInnovation_tail_half {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E : Set Ω, MeasurableSet[beforeMenu X n] E →
      P.real E / 2 ≤ P.real (E ∩ {x | ∀ l ≥ n, ‖cumulativeInnovation D X β κ v₀ x l -
        cumulativeInnovation D X β κ v₀ x n‖ ≤ ε}) := by
  let γ := commonGain (retainedPrior D κ)
  have ht : Tendsto (fun n => ∑' j, γ (n+j) ^ 2) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun j => γ j ^ 2)
  have hc := ht.const_mul ((1+M₂) / ε ^ 2)
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with n hn
  intro E hE
  have hbad := (h.cumulativeInnovation_tail_le hm n hE hε).trans
    (mul_le_mul_of_nonneg_left hn.le measureReal_nonneg)
  have hsum := measureReal_inter_add_sdiff (μ := P) (s := E)
    (h.crossing_measurable hm n continuous_norm.measurable ε)
  rw [sdiff_eq, compl_ofPred] at hsum
  simp only [not_exists, not_and, not_lt] at hsum
  linarith

/-- Even an arbitrarily rare positive-probability entry at a sufficiently
late deterministic date retains positive probability with a uniformly quiet
future tail. No lower bound on the entry probability is needed. -/
theorem ObjectiveSampling.cumulativeInnovation_tail_pos {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E : Set Ω, MeasurableSet[beforeMenu X n] E → 0 < P E →
      0 < P (E ∩ {x | ∀ l ≥ n, ‖cumulativeInnovation D X β κ v₀ x l -
        cumulativeInnovation D X β κ v₀ x n‖ ≤ ε}) := by
  filter_upwards [h.cumulativeInnovation_tail_half hm hε] with n hn
  intro E hE hpos
  have hp : 0 < P.real E := ENNReal.toReal_pos hpos.ne' (measure_ne_top P E)
  have hgood := (half_pos hp).trans_le (hn E hE)
  apply pos_of_ne_zero
  intro hzero
  rw [Measure.real_def, hzero, ENNReal.toReal_zero] at hgood
  exact lt_irrefl _ hgood

end CQL.Probability
