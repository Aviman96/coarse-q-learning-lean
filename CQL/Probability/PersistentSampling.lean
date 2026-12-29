module

public import CQL.Probability.FrequencyLaw
public import CQL.Probability.SamplingBounds
public import CQL.Probability.ValuationBounds
public import CQL.Probability.ObservedProcess

/-! Appendix A.4, lines 266–311, PDF p. 50. The harmonic process has a pathwise
bound, positive lower limiting historical frequencies, and persistent sampling. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace CQL.Probability

private theorem frequency_floor (N : ℕ → ℕ) (L : ℕ → ℝ) {κ χ b : ℝ}
    (hk : 0 < κ) (hχ : 0 < χ) (hb : 0 < b) (hl : ∀ k, b ≤ L k)
    (ha : Tendsto (fun n : ℕ => (N n : ℝ) / (n:ℝ) - (∑ j ∈ Finset.range n, L j) / (n:ℝ))
      atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, b/4 ≤ (κ + (N n:ℝ))/(χ + (n:ℝ))) ∧ Tendsto N atTop atTop := by
  have hc : ∀ᶠ n : ℕ in atTop, b/2 * (n:ℝ) ≤ (N n:ℝ) := by
    filter_upwards [ha.eventually_const_lt (show -(b/2) < 0 by linarith), eventually_gt_atTop 0] with n hn hp
    have hp' : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
    have sum : (n:ℝ)*b ≤ ∑ j ∈ Finset.range n, L j := by
      simpa using (Finset.sum_le_sum (s := Finset.range n) (fun j _ => hl j))
    have h := (lt_div_iff₀ hp').mp (show b/2 < (N n:ℝ)/(n:ℝ) by
      have := (le_div_iff₀ hp').mpr (by simpa only [mul_comm] using sum : b*(n:ℝ) ≤ _)
      linarith)
    exact h.le
  constructor
  · filter_upwards [hc, tendsto_natCast_atTop_atTop.eventually_ge_atTop χ] with n hn hnχ
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hχ (Nat.cast_nonneg n))).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hnχ)]
  · have hreal := tendsto_atTop_mono' atTop hc (Tendsto.const_mul_atTop (show 0 < b/2 by linarith) tendsto_natCast_atTop_atTop)
    exact tendsto_atTop.mpr fun m => (hreal.eventually_ge_atTop (m:ℝ)).mono fun n hn => by exact_mod_cast hn

/-- Minimum on a nonempty finite set of retained coordinates. -/
def minimumCoordinate {I : Type*} [Fintype I] (hi : Nonempty I) (f : I → ℝ) : ℝ :=
  let := hi
  Finset.univ.inf' Finset.univ_nonempty f

private theorem minimum_liminf {I : Type*} [Fintype I] (hi : Nonempty I) (f : ℕ → I → ℝ)
    (hl : ∀ i, ∃ b > 0, ∀ᶠ n in atTop, b ≤ f n i)
    (hu : ∃ i, ∀ᶠ n in atTop, f n i ≤ 2) :
    0 < liminf (fun n => minimumCoordinate hi (f n)) atTop := by
  let := hi
  choose b hb he using hl
  have hpos : 0 < minimumCoordinate hi b := (Finset.lt_inf'_iff (f := b) Finset.univ_nonempty).mpr (fun i _ => hb i)
  refine hpos.trans_le (le_liminf_of_le ?_ ?_)
  · obtain ⟨i,h⟩ := hu
    exact isCoboundedUnder_ge_of_eventually_le atTop (h.mono fun n hn =>
      (Finset.inf'_le (f n) (Finset.mem_univ i)).trans hn)
  · filter_upwards [eventually_all.mpr he] with n hn
    exact Finset.le_inf' Finset.univ_nonempty (f n) fun i _ => (Finset.inf'_le b (Finset.mem_univ i)).trans (hn i)

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

/-- A physical menu drawn at a given date has positive primitive mass almost surely. -/
theorem ObjectiveSampling.menuMass_pos_ae (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    ∀ᵐ x ∂P, 0 < D.mass (X.menu k x) := by
  have each (p : PhysicalMenu A) : ∀ᵐ x ∂P, X.menu k x = p → 0 < D.mass p := by
    by_cases hp : 0 < D.mass p
    · exact ae_of_all _ fun _ _ => hp
    have hz := le_antisymm (le_of_not_gt hp) (D.mass_nonneg p)
    have hzero : P ((X.menu k) ⁻¹' {p}) = 0 := by
      have e := ((h.drawMenu k) {p} (measurableSet_singleton _)).2 univ MeasurableSet.univ
      simpa [physicalMenuLaw_singleton, hz] using e
    have hne : ∀ᵐ x ∂P, X.menu k x ≠ p := by
      have hset : X.menu k ⁻¹' {p} = {x | X.menu k x = p} := by ext x; simp
      rw [hset] at hzero
      rw [ae_iff]
      simpa only [not_not] using hzero
    filter_upwards [hne] with x hx
    exact fun e => (hx e).elim
  filter_upwards [ae_all_iff.mpr each] with x hx
  exact hx (X.menu k x) rfl

/-- All dates and the original label convention. Null physical menus occur on a
null event, and the supported implemented alternative belongs to the chosen class. -/
theorem ObjectiveSampling.activeChoices (h : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k, X.choice k x ∈ D.activeLabels := by
  filter_upwards [ae_all_iff.mpr h.menuMass_pos_ae, h.supportedArm] with x hm ha k
  exact (D.mem_activeLabels _).2 ⟨X.menu k x, hm k, (representatives_nonempty_iff _ _ _).mp ⟨_,ha k⟩⟩

/-- Historical denominator on the manuscript's retained labels. -/
def retainedPrior (D : ObjectiveModel A S) (κ : Prior S) : Prior D.ActiveClass :=
  ⟨fun s => κ.val s.val, fun s => κ.property s.val⟩

def retainedFrequency (D : ObjectiveModel A S) (κ : Prior S) (X : Draws Ω A S) (k : ℕ) (x : Ω)
    (s : D.ActiveClass) : ℝ :=
  (κ.val s.val + (visitsBefore (fun j => X.choice j x) k s.val : ℝ)) /
    (priorMass (retainedPrior D κ) + k)

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
private theorem sampling_on_path (x : Ω) {I : Type*} [Fintype I] (hi : Nonempty I)
    (label : I → D.ActiveClass) (χ : ℝ) (hχ : 0 < χ)
    {B : ℝ} (hb : ∀ k, ‖D.restrictValuation (pathValue X κ v₀ k x)‖ ≤ B)
    (ha : ∀ s : S, Tendsto (fun n : ℕ => (visitsBefore (fun j => X.choice j x) n s : ℝ) / (n:ℝ) -
      (∑ k ∈ Finset.range n, choicePropensity D X β κ v₀ k s x) / (n:ℝ)) atTop (𝓝 0)) :
    let c := fun j => X.choice j x
    let nu := fun (n : ℕ) (i : I) => (κ.val (label i).val + (visitsBefore c n (label i).val : ℝ)) / (χ + (n:ℝ))
    0 < liminf (fun n => minimumCoordinate hi (nu n)) atTop ∧
    (∀ i, Tendsto (fun n => visitsBefore c n (label i).val) atTop atTop) ∧
    ∀ i, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, visitIndicator c k (label i).val * gain κ c k (label i).val)
      atTop atTop ∧ Summable (fun k => (visitIndicator c k (label i).val * gain κ c k (label i).val)^2) := by
  let c := fun j => X.choice j x
  let b (i : I) := availability D.reducedTree (label i) / (Fintype.card D.ActiveClass : ℝ) * Real.exp (-2*(β:ℝ)*B)
  have hbpos (i : I) : 0 < b i := (physicalPropensity_lower D β _ B (hb 0) (label i)).1
  have res (i : I) := frequency_floor (fun n => visitsBefore c n (label i).val)
    (fun n => choicePropensity D X β κ v₀ n (label i).val x) (κ.property (label i).val) hχ (hbpos i)
    (fun n => (physicalPropensity_lower D β _ B (hb n) (label i)).2) (ha (label i).val)
  refine ⟨minimum_liminf hi _ (fun i => ⟨b i / 4, div_pos (hbpos i) (by norm_num), (res i).1⟩) ?_,
    fun i => (res i).2, fun i => ⟨(effectiveGain_sums κ c (label i).val).1 (res i).2,
      (effectiveGain_sums κ c (label i).val).2⟩⟩
  obtain ⟨i⟩ := hi
  refine ⟨i, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (κ.val (label i).val)] with n hn
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hχ (Nat.cast_nonneg n))).mpr
  have hN : visitsBefore c n (label i).val ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  have hN' : (visitsBefore c n (label i).val : ℝ) ≤ n := by exact_mod_cast hN
  linarith


variable [IsProbabilityMeasure P]

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
private theorem restriction_bound (v : Valuation S) {B : ℝ} (hb : ‖v‖ ≤ B) :
    ‖D.restrictValuation v‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg v).trans hb)).mpr fun s => (norm_le_pi_norm v s.val).trans hb

/-- Proposition A.4 with arbitrary original labels. Both the class index and
the total prior mass in the historical frequencies are restricted to positive availability. -/
theorem ObjectiveSampling.activeBoundednessAndSampling (h : ObjectiveSampling D R X P β κ v₀)
    {M₂ : ℝ} (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, (∀ k, X.choice k x ∈ D.activeLabels) ∧
      (∃ B : ℝ, ∀ k, ‖D.restrictValuation (pathValue X κ v₀ k x)‖ ≤ B) ∧
      0 < liminf (fun k => minimumCoordinate D.reducedSupport.nonempty_class (retainedFrequency D κ X k x)) atTop ∧
      (∀ s : D.ActiveClass, Tendsto (fun k => visitsBefore (fun j => X.choice j x) k s.val) atTop atTop) ∧
      ∀ s : D.ActiveClass,
        Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, choiceIndicator X k s.val x * gain κ (fun j => X.choice j x) k s.val)
          atTop atTop ∧ Summable (fun k => (choiceIndicator X k s.val x * gain κ (fun j => X.choice j x) k s.val)^2) := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [h.activeChoices, h.valuationsBounded hm, h.frequencyLaw] with x hc hv hf
  obtain ⟨B,hb⟩ := hv
  have hh (k : ℕ) : ‖D.restrictValuation (pathValue X κ v₀ k x)‖ ≤ B := restriction_bound _ (hb k)
  exact ⟨hc, ⟨B, hh⟩, sampling_on_path x D.reducedSupport.nonempty_class id _ (priorMass_pos (retainedPrior D κ))
    hh (fun s => (hf s).2)⟩

/-- Proposition A.4 on the maintained manuscript domain. The released original
frequency formula is used for every class on one event of probability one. -/
theorem ObjectiveSampling.boundednessAndSampling (h : ObjectiveSampling D R X P β κ v₀)
    {M₂ : ℝ} (hm : RewardMoments D R M₂) (hret : ∀ s : S, s ∈ D.activeLabels) :
    ∀ᵐ x ∂P, (∃ B : ℝ, ∀ k, ‖pathValue X κ v₀ k x‖ ≤ B) ∧
      0 < liminf (fun k => minimumCoordinate (D.reducedSupport.nonempty_class.map Subtype.val)
        (learningFrequency κ (fun j => X.choice j x) k)) atTop ∧
      (∀ s, Tendsto (fun k => visitsBefore (fun j => X.choice j x) k s) atTop atTop) ∧
      ∀ s, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, choiceIndicator X k s x * gain κ (fun j => X.choice j x) k s)
          atTop atTop ∧ Summable (fun k => (choiceIndicator X k s x * gain κ (fun j => X.choice j x) k s)^2) := by
  let hn := D.reducedSupport.nonempty_class.map Subtype.val
  let : Nonempty S := hn
  filter_upwards [h.valuationsBounded hm, h.frequencyLaw] with x hv hf
  obtain ⟨B,hb⟩ := hv
  exact ⟨⟨B,hb⟩, sampling_on_path x hn (fun s => ⟨s, hret s⟩) _ (priorMass_pos κ)
    (fun k => restriction_bound _ (hb k)) (fun s => (hf s).2)⟩

end CQL.Probability
