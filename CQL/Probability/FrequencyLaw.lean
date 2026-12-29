module

public import CQL.Core.Reduction
public import CQL.Probability.ObjectiveTransition
public import CQL.Probability.MartingaleSums
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries

/-! Appendix A.4, equation (A.9), physical PDF p. 50. The class-indicator
innovation is centered at the full physical pre-menu history. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace CQL.Probability

/-- The independently checked M00 calendar Kronecker lemma from
`Audit/M00/mathlib/Kronecker.lean`. The series uses chronological partial sums. -/
theorem kronecker_calendar (z : ℕ → ℝ) {a : ℝ}
    (h : Tendsto (fun n => ∑ i ∈ Finset.range n, z i / ((i : ℝ) + 1)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, z i) / (n : ℝ)) atTop (𝓝 0) := by
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, z i / ((i : ℝ) + 1)
  have step (n : ℕ) : partialSum (n + 1) = partialSum n + z n / ((n : ℝ) + 1) :=
    Finset.sum_range_succ _ _
  have identity (n : ℕ) :
      ∑ i ∈ Finset.range n, z i = (n : ℝ) * partialSum n - ∑ i ∈ Finset.range n, partialSum i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (f := z), ih, Finset.sum_range_succ (f := partialSum), step, Nat.cast_succ]
      have hne : (n : ℝ) + 1 ≠ 0 := ((Nat.cast_nonneg n).trans_lt (lt_add_one _)).ne'
      field_simp [hne]
      ring
  have hlim : Tendsto partialSum atTop (𝓝 a) := h
  have hdiff := hlim.sub hlim.cesaro
  rw [sub_self] at hdiff
  apply hdiff.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [identity]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hne]

variable {Ω A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

def pathValue (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S) (k : ℕ) (x : Ω) :=
  learningValuation κ v₀ (fun j => X.choice j x) (fun j => reward X j x) k

def choiceIndicator (X : Draws Ω A S) (k : ℕ) (s : S) (x : Ω) := visitIndicator (fun j => X.choice j x) k s

def choicePropensity (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
    (κ : Prior S) (v₀ : Valuation S) (k : ℕ) (s : S) (x : Ω) :=
  D.physicalPropensity β (pathValue X κ v₀ k x) s

variable (h : ObjectiveSampling D R X P β κ v₀)

omit [IsProbabilityMeasure P] in
include h in
theorem ObjectiveSampling.propensity_measurable (k : ℕ) (s : S) :
    Measurable[beforeMenu X k] (choicePropensity D X β κ v₀ k s) := by
  let := h.classDiscrete
  have hv := ((measurable_valueAtHistory κ v₀ k).comp (comap_measurable (past (observed D X) k))).mono
    (observedInfo_le_beforeMenu D X k) le_rfl
  simp only [Function.comp_def, valueAtHistory_past] at hv
  exact Finset.measurable_fun_sum _ fun p _ =>
    measurable_const.mul ((measurable_logit β (p.val.image D.classOf) s).comp hv)

omit [Fintype S] [MeasurableSpace A] [MeasurableSpace S] mΩ in
private theorem propensity_bounds (k : ℕ) (s : S) (x : Ω) :
    0 ≤ choicePropensity D X β κ v₀ k s x ∧ choicePropensity D X β κ v₀ k s x ≤ 1 := by
  let v := pathValue X κ v₀ k x
  change 0 ≤ ∑ p, D.mass p * logit β v (p.val.image D.classOf) s ∧ _ ≤ 1
  refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (D.mass_nonneg _) (logit_nonneg _ _ _ _), ?_⟩
  exact (Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (D.mass_nonneg _) (logit_le_one β v _ s)).trans_eq D.sum_mass

omit [IsProbabilityMeasure P] in
include h in
private theorem ObjectiveSampling.choiceEvent (k : ℕ) (s : S) {H : Set Ω}
    (hH : MeasurableSet[beforeMenu X k] H) :
    P (H ∩ (X.choice k) ⁻¹' {s}) = ∫⁻ x in H, ENNReal.ofReal (choicePropensity D X β κ v₀ k s x) ∂P := by
  let := h.classDiscrete
  let V (x : Ω) := valueAtHistory κ v₀ (past (observed D X) k x)
  have hV : Measurable[beforeMenu X k] V :=
    ((measurable_valueAtHistory κ v₀ k).comp (comap_measurable _)).mono (observedInfo_le_beforeMenu D X k) le_rfl
  have hc := HasStepLaw.eliminateFinite (h.beforeMenu_le k) (h.menuMeasurable k) (h.drawMenu k)
    (K := fun p x => classLaw β (V x) (p.val.image D.classOf)) (fun p B _ => ?_) (h.drawClass k)
  · have he := (hc {s} (measurableSet_singleton s)).2 H hH
    simp only [sum_apply, smul_apply, smul_eq_mul, physicalMenuLaw_singleton, classLaw_singleton,
      ← ENNReal.ofReal_mul (D.mass_nonneg _), ← ENNReal.ofReal_sum_of_nonneg
      (fun p _ => mul_nonneg (D.mass_nonneg p) (logit_nonneg β _ _ _)), V, valueAtHistory_past] at he
    exact he
  · unfold classLaw
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun j _ => (((measurable_logit β _ j).comp hV).ennreal_ofReal).mul measurable_const

omit [IsProbabilityMeasure P] in
private theorem ObjectiveSampling.indicator_measurable_next (k : ℕ) (s : S) :
    Measurable[h.filtration (k+1)] (choiceIndicator X k s) := by
  let := h.classDiscrete
  have hc := (historyInfo_eval (physical X) (Nat.lt_succ_self k)).snd.fst
  exact Measurable.ite (hc (measurableSet_singleton s)) measurable_const measurable_const

include h in
theorem ObjectiveSampling.indicator_condExp (k : ℕ) (s : S) :
    P[choiceIndicator X k s | beforeMenu X k] =ᵐ[P] choicePropensity D X β κ v₀ k s := by
  let := h.classDiscrete
  have hi := (h.indicator_measurable_next k s).mono (h.beforeMenu_le (k+1)) le_rfl
  have hz := h.propensity_measurable k s
  have hzI : Integrable (choicePropensity D X β κ v₀ k s) P := Integrable.of_bound
    (hz.mono (h.beforeMenu_le k) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (propensity_bounds k s x).1]; exact (propensity_bounds k s x).2)
  have hiI : Integrable (choiceIndicator X k s) P :=
    Integrable.of_bound hi.aestronglyMeasurable 1 (ae_of_all _ fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)
  apply (ae_eq_condExp_of_forall_setIntegral_eq (h.beforeMenu_le k) hiI
    (fun _ _ _ => hzI.integrableOn) (fun H hH _ => ?_) hz.stronglyMeasurable.aestronglyMeasurable).symm
  let U := X.choice k ⁻¹' {s}
  have hu : MeasurableSet U := h.classMeasurable k (measurableSet_singleton _)
  have hind : choiceIndicator X k s = U.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : X.choice k x = s <;> simp [choiceIndicator, visitIndicator, U, Set.indicator, hx]
  rw [hind, setIntegral_indicator hu, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    h.choiceEvent k s hH]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (propensity_bounds k s x).1) hzI.aestronglyMeasurable.restrict


include h in
/-- Conditional centering gives the chronologically convergent signed series and (A.9)
on a common probability-one event, without assumptions on the observed rewards' moments. -/
theorem ObjectiveSampling.frequencyLaw :
    ∀ᵐ x ∂P, ∀ s : S,
      (∃ l : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        (choiceIndicator X k s x - choicePropensity D X β κ v₀ k s x) / ((k:ℝ)+1)) atTop (𝓝 l)) ∧
      Tendsto (fun n : ℕ => (visitsBefore (fun j => X.choice j x) n s : ℝ) / (n:ℝ) -
        (∑ k ∈ Finset.range n, choicePropensity D X β κ v₀ k s x) / (n:ℝ)) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro s
  let F := h.filtration
  let I (k : ℕ) := choiceIndicator X k s
  let L (k : ℕ) := choicePropensity D X β κ v₀ k s
  let w (k : ℕ) := 1 / ((k:ℝ)+1)
  let d (k : ℕ) := w k • (I k - L k)
  have hi (k : ℕ) : Measurable[F (k+1)] (I k) := h.indicator_measurable_next k s
  have hl (k : ℕ) : Measurable[F k] (L k) := h.propensity_measurable k s
  have hI (k : ℕ) (x : Ω) : 0 ≤ I k x ∧ I k x ≤ 1 := by
    unfold I choiceIndicator visitIndicator; split <;> norm_num
  have hL (k : ℕ) (x : Ω) : 0 ≤ L k x ∧ L k x ≤ 1 := propensity_bounds k s x
  have wpos (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hiI (k : ℕ) : Integrable (I k) P := Integrable.of_bound
    ((hi k).mono (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI k x).1]; exact (hI k x).2)
  have hLI (k : ℕ) : Integrable (L k) P := Integrable.of_bound
    ((hl k).mono (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL k x).1]; exact (hL k x).2)
  have hd (k : ℕ) : Measurable[F (k+1)] (d k) :=
    ((hi k).sub ((hl k).mono (F.mono (Nat.le_succ k)) le_rfl)).const_smul _
  have habs (k : ℕ) (x : Ω) : |d k x| ≤ w k := by
    change |w k * (I k x - L k x)| ≤ w k
    rw [abs_mul, abs_of_pos (wpos k)]
    apply mul_le_of_le_one_right (wpos k).le
    exact abs_le.mpr ⟨by linarith [(hI k x).1, (hL k x).2], by linarith [(hI k x).2, (hL k x).1]⟩
  have h2 (k : ℕ) : MemLp (d k) 2 P := MemLp.of_bound
    ((hd k).mono (F.le _) le_rfl).aestronglyMeasurable (w k) (ae_of_all _ (habs k))
  have hzero (k : ℕ) : P[d k | F k] =ᵐ[P] 0 := by
    have hc : P[I k | F k] =ᵐ[P] L k := h.indicator_condExp k s
    have hsub := condExp_sub (hiI k) (hLI k) (F k)
    rw [condExp_of_stronglyMeasurable (F.le _) (hl k).stronglyMeasurable (hLI k)] at hsub
    filter_upwards [condExp_smul (μ := P) (w k) (I k - L k) (F k), hsub, hc] with x hx hy hz
    change P[d k | F k] x = 0
    change P[d k | F k] x = w k * P[I k - L k | F k] x at hx
    change P[I k - L k | F k] x = P[I k | F k] x - L k x at hy
    rw [hx, hy, hz, sub_self, mul_zero]
  have hb : Summable (fun k => (w k)^2) := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    apply hs.congr
    intro n
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast]
    norm_num [w, div_pow]
  have hbudget (n : ℕ) : (∑ k ∈ Finset.range n, ∫ x, d k x ^ 2 ∂P) ≤ ∑' k, (w k)^2 := by
    apply le_trans (b := ∑ k ∈ Finset.range n, (w k)^2) ?_ (hb.sum_le_tsum _ fun k _ => sq_nonneg _)
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ ∫ _ : Ω, (w k)^2 ∂P := integral_mono (h2 k).integrable_sq (integrable_const _) fun x =>
        (sq_abs (d k x)) ▸ (pow_le_pow_left₀ (abs_nonneg _) (habs k x) 2)
      _ = _ := by simp
  filter_upwards [chronologicalSum_ae_tendsto hd h2 hzero _ hbudget] with x hx
  obtain ⟨l, hh⟩ := hx
  have he : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      (I k x - L k x) / ((k:ℝ)+1)) atTop (𝓝 l) := by
    simpa only [chronologicalSum, d, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, w, one_div, div_eq_inv_mul, mul_one] using hh
  refine ⟨⟨l,he⟩, ?_⟩
  have hav := kronecker_calendar (fun k => I k x - L k x) he
  simpa only [Finset.sum_sub_distrib, sub_div, visitsBefore_eq_sum_indicator, I, L, choiceIndicator] using hav

end CQL.Probability
