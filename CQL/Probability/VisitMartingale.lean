module

public import CQL.Probability.AdaptiveMoments
public import CQL.Probability.MartingaleSums
public import CQL.Probability.VisitSums

/-!
# Martingale law on adaptively selected visits

Appendix A, Lemma A.3, (A.6)–(A.7), lines 228–264, PDF pp. 49–50. Each increment
uses the before-period count and the current class, revealed before the reward.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace CQL.Probability

variable {Ω S : Type*} [DecidableEq S]

/-- Selected-class error divided by the actual next visit's weight. -/
def visitIncrement (κ : Prior S) (choose : ℕ → Ω → S) (r m : ℕ → Ω → ℝ) (s : S)
    (k : ℕ) (x : Ω) : ℝ :=
  visitIndicator (fun j => choose j x) k s * (r k x - m k x) /
    (κ.val s + (visitsBefore (fun j => choose j x) k s : ℝ) + 1)

/-- The multiplier of the reward innovation at the pre-reward information. -/
def visitWeight (κ : Prior S) (choose : ℕ → Ω → S) (s : S) (k : ℕ) (x : Ω) : ℝ :=
  visitIndicator (fun j => choose j x) k s /
    (κ.val s + (visitsBefore (fun j => choose j x) k s : ℝ) + 1)

private theorem visitIncrement_eq_mul (κ : Prior S) (choose : ℕ → Ω → S)
    (r m : ℕ → Ω → ℝ) (s : S) (k : ℕ) :
    visitIncrement κ choose r m s k = visitWeight κ choose s k * (r k - m k) := by
  funext x
  unfold visitIncrement visitWeight
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  ring

theorem visitWeight_sq (κ : Prior S) (choose : ℕ → Ω → S) (s : S) (k : ℕ) (x : Ω) :
    visitWeight κ choose s k x ^ 2 =
      visitIndicator (fun j => choose j x) k s *
        (1 / (κ.val s + (visitsBefore (fun j => choose j x) k s : ℝ) + 1) ^ 2) := by
  by_cases h : choose k x = s <;> simp [visitWeight, visitIndicator, h]

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
/-- A before-period count is measurable with respect to any information that contains
each of the previous choices. -/
theorem measurable_visitsBefore_of_past [MeasurableSingletonClass S]
    (choose : ℕ → Ω → S) (s : S) (n : ℕ) (hpast : ∀ j < n, Measurable (choose j)) :
    Measurable (fun x => visitsBefore (fun j => choose j x) n s) := by
  induction n with
  | zero => simpa only [visitsBefore_zero] using (measurable_const (a := (0 : ℕ)))
  | succ n ih =>
    have hmark : Measurable (fun x => if choose n x = s then (1 : ℕ) else 0) :=
      Measurable.ite (hpast n (Nat.lt_succ_self n) (measurableSet_singleton s))
        measurable_const measurable_const
    have hprev := ih fun j hj => hpast j (Nat.lt_succ_of_lt hj)
    simp only [visitsBefore_eq_count, Nat.count_succ] at hprev ⊢
    exact hprev.add hmark

variable {P : Measure Ω} {F : Filtration ℕ mΩ} {G : ℕ → MeasurableSpace Ω}
variable {choose : ℕ → Ω → S} {r m : ℕ → Ω → ℝ} {M₂ : ℝ}
variable (h : AdaptiveMoments P F G choose r m M₂)
include h

theorem AdaptiveMoments.visitsBefore_measurable (n : ℕ) (s : S) :
    Measurable[F n] (fun x => visitsBefore (fun j => choose j x) n s) := by
  let := h.classDiscrete
  exact measurable_visitsBefore_of_past (mΩ := F n) choose s n fun j hj =>
    (h.choiceKnown j).mono ((h.after j).trans (F.mono hj)) le_rfl

theorem AdaptiveMoments.gainDenominator_measurable (κ : Prior S) (s : S) (k : ℕ) :
    Measurable[F k] (fun x => κ.val s + (visitsBefore (fun j => choose j x) k s : ℝ) + 1) :=
  (measurable_const.add ((measurable_of_countable (f := fun j : ℕ => (j : ℝ))).comp (h.visitsBefore_measurable k s))).add_const 1

theorem AdaptiveMoments.visitIndicator_measurable (s : S) (k : ℕ) :
    Measurable[G k] (fun x => visitIndicator (fun j => choose j x) k s) := by
  let := h.classDiscrete
  exact Measurable.ite ((h.choiceKnown k) (measurableSet_singleton s))
    measurable_const measurable_const

theorem AdaptiveMoments.visitWeight_measurable (κ : Prior S) (s : S) (k : ℕ) :
    Measurable[G k] (visitWeight κ choose s k) :=
  (h.visitIndicator_measurable s k).div ((h.gainDenominator_measurable κ s k).mono (h.before k) le_rfl)

variable [IsProbabilityMeasure P]

omit [DecidableEq S] in
private theorem AdaptiveMoments.weightedMoments (k : ℕ) {w : Ω → ℝ} (hw : Measurable[G k] w)
    (hb : MemLp w ⊤ P) :
    MemLp (w * (r k - m k)) 2 P ∧ (P[w * (r k - m k) | G k] =ᵐ[P] 0) ∧
      ∀ᵐ x ∂P, P[(w * (r k - m k)) ^ 2 | G k] x ≤ w x ^ 2 * M₂ := by
  have hG := (h.after k).trans (F.le _)
  have hr : AEStronglyMeasurable (r k) P := ((h.rewardKnownNext k).mono (F.le _) le_rfl).aestronglyMeasurable
  exact boundedWeight_conditionalMoments hG ((memLp_two_iff_integrable_sq hr).2
    (h.squareIntegrable k)) (h.centerKnown k) (h.conditionalMean k) (h.conditionalSecondMoment k) hw hb

/-- At the smaller pre-menu filtration the second moment of the selected error is
bounded by the conditional visit probability times the primitive second-moment bound. -/
theorem AdaptiveMoments.selectedNoise_moments (s : S) (k : ℕ) :
    let I := fun x => visitIndicator (fun j => choose j x) k s
    let e := I * (r k - m k)
    (P[e | F k] =ᵐ[P] 0) ∧ ∀ᵐ x ∂P, P[e ^ 2 | F k] x ≤ M₂ * P[I | F k] x := by
  let I := fun x => visitIndicator (fun j => choose j x) k s
  let e := I * (r k - m k)
  have hG := (h.after k).trans (F.le _)
  have hI : Measurable[G k] I := h.visitIndicator_measurable s k
  have htop : MemLp I ⊤ P := by
    apply memLp_top_of_bound (hI.mono hG le_rfl).aestronglyMeasurable 1
    exact .of_forall fun x => by by_cases hc : choose k x = s <;> simp [I, visitIndicator, hc]
  obtain ⟨_, hzero, hsq⟩ := h.weightedMoments k hI htop
  refine ⟨condExp_zero_of_condExp_zero (h.before k) hG hzero, ?_⟩
  have hle : P[e ^ 2 | G k] ≤ᵐ[P] M₂ • I := by
    filter_upwards [hsq] with x hx
    change P[e ^ 2 | G k] x ≤ M₂ * I x
    exact hx.trans_eq (by by_cases hc : choose k x = s <;> simp [I, visitIndicator, hc])
  have htower := condExp_condExp_of_le (μ := P) (f := e ^ 2) (h.before k) hG
  have hmono := condExp_mono (m := F k) integrable_condExp
    ((htop.integrable le_top).smul M₂) hle
  filter_upwards [htower, hmono, condExp_smul (μ := P) M₂ I (F k)] with x ht hm hc
  exact ht ▸ hm.trans_eq hc

omit [IsProbabilityMeasure P] in
theorem AdaptiveMoments.visitWeight_memLp_top (κ : Prior S) (s : S) (k : ℕ) :
    MemLp (visitWeight κ choose s k) ⊤ P := by
  have hG := (h.after k).trans (F.le _)
  apply memLp_top_of_bound ((h.visitWeight_measurable κ s k).mono hG le_rfl).aestronglyMeasurable 1
  refine .of_forall fun x => ?_
  have hpos := prior_add_visitsBefore_pos κ (fun j => choose j x) k s
  by_cases hc : choose k x = s
  · simp only [visitWeight, visitIndicator, hc, ite_true, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (κ.val s + (visitsBefore (fun j => choose j x) k s : ℝ) + 1))]
    exact (div_le_one (by linarith)).2 (by linarith)
  · simp [visitWeight, visitIndicator, hc]

private theorem AdaptiveMoments.incrementMoments (κ : Prior S) (s : S) (k : ℕ) :
    MemLp (visitIncrement κ choose r m s k) 2 P ∧
      (P[visitIncrement κ choose r m s k | F k] =ᵐ[P] 0) ∧
      ∀ᵐ x ∂P, P[(visitIncrement κ choose r m s k) ^ 2 | G k] x ≤
        visitWeight κ choose s k x ^ 2 * M₂ := by
  rw [visitIncrement_eq_mul]
  obtain ⟨hLp, hz, hsq⟩ := h.weightedMoments k (h.visitWeight_measurable κ s k)
    (h.visitWeight_memLp_top κ s k)
  exact ⟨hLp, condExp_zero_of_condExp_zero (h.before k) ((h.after k).trans (F.le _)) hz, hsq⟩

omit [IsProbabilityMeasure P] in
private theorem AdaptiveMoments.incrementMeasurable (κ : Prior S) (s : S) (k : ℕ) :
    Measurable[F (k + 1)] (visitIncrement κ choose r m s k) := by
  rw [visitIncrement_eq_mul]
  exact ((h.visitWeight_measurable κ s k).mono (h.after k) le_rfl).mul
    ((h.rewardKnownNext k).sub ((h.centerKnown k).mono (h.after k) le_rfl))

omit [DecidableEq S] in
theorem AdaptiveMoments.secondMoment_nonneg : 0 ≤ M₂ := by
  have hpos : (0 : Ω → ℝ) ≤ᵐ[P] P[fun x => r 0 x ^ 2 | G 0] :=
    condExp_nonneg (.of_forall fun x => sq_nonneg _)
  obtain ⟨x, hp, hM⟩ := (hpos.and (h.conditionalSecondMoment 0)).exists
  exact hp.trans hM

/-- The finite predictable square-budget estimate, valid for every class and horizon. -/
theorem AdaptiveMoments.incrementBudget (κ : Prior S) (s : S) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∫ x, visitIncrement κ choose r m s k x ^ 2 ∂P) ≤
      M₂ * ∑' j : ℕ, 1 / (κ.val s + (j : ℝ) + 1) ^ 2 := by
  let w := visitWeight κ choose s
  let d := visitIncrement κ choose r m s
  let B := ∑' j : ℕ, 1 / (κ.val s + (j : ℝ) + 1) ^ 2
  have hw2 (k) : Integrable (fun x => w k x ^ 2) P :=
    ((h.visitWeight_memLp_top κ s k).mono_exponent (show 2 ≤ ⊤ by simp)).integrable_sq
  have hstep (k) : (∫ x, d k x ^ 2 ∂P) ≤ (∫ x, w k x ^ 2 ∂P) * M₂ := by
    rw [← integral_mul_const]
    calc
      _ = ∫ x, P[d k ^ 2 | G k] x ∂P := (integral_condExp ((h.after k).trans (F.le _))).symm
      _ ≤ _ := integral_mono_ae integrable_condExp ((hw2 k).mul_const _) (h.incrementMoments κ s k).2.2
  have hpath (x) : ∑ k ∈ Finset.range n, w k x ^ 2 ≤ B := by
    simp only [w, visitWeight_sq]
    exact sum_visitGain_sq_le _ (κ.property s) _ s n
  calc
    _ ≤ ∑ k ∈ Finset.range n, (∫ x, w k x ^ 2 ∂P) * M₂ := Finset.sum_le_sum fun k _ => hstep k
    _ = (∫ x, ∑ k ∈ Finset.range n, w k x ^ 2 ∂P) * M₂ := by
      rw [integral_finsetSum _ fun k _ => hw2 k, Finset.sum_mul]
    _ ≤ B * M₂ := by
      apply mul_le_mul_of_nonneg_right _ h.secondMoment_nonneg
      simpa using integral_mono (integrable_finsetSum _ fun k _ => hw2 k) (integrable_const B) hpath
    _ = _ := mul_comm _ _

/-- The visit-normalized martingale and both uniform second-moment bounds. -/
theorem adaptiveVisitBounds (κ : Prior S) (s : S) :
    let b := fun j : ℕ => 1 / (κ.val s + (j : ℝ) + 1) ^ 2
    let d := visitIncrement κ choose r m s
    Summable b ∧ Martingale (chronologicalSum d) F P ∧
      (∀ n, MemLp (chronologicalSum d n) 2 P) ∧
      (∀ n, (∑ k ∈ Finset.range n, ∫ x, d k x ^ 2 ∂P) ≤ M₂ * ∑' j, b j) ∧
      (∀ n, (∫ x, chronologicalSum d n x ^ 2 ∂P) ≤ M₂ * ∑' j, b j) := by
  have hd := h.incrementMeasurable κ s
  have hL (k) := (h.incrementMoments κ s k).1
  have hz (k) := (h.incrementMoments κ s k).2.1
  exact ⟨summable_visitGain_sq _ (κ.property s), chronologicalSum_martingale hd hL hz,
    chronologicalSum_memLp hL, h.incrementBudget κ s, fun n =>
      (chronologicalSum_integral_sq hd hL hz n).trans_le (h.incrementBudget κ s n)⟩

/-- On one probability-one set the chronological signed series converges for every
class. Divergence of a class's visit count implies its normalized cumulative error vanishes. -/
theorem adaptiveVisitLaw (κ : Prior S) :
    ∀ᵐ x ∂P, ∀ s : S,
      let N := fun n => visitsBefore (fun j => choose j x) n s
      let e := fun j => visitIndicator (fun t => choose t x) j s * (r j x - m j x)
      (∃ l : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        e j / (κ.val s + (N j : ℝ) + 1)) atTop (𝓝 l)) ∧
      (Tendsto N atTop atTop → Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, e j) /
        (κ.val s + (N n : ℝ))) atTop (𝓝 0)) := by
  let := h.classFinite
  apply ae_all_iff.2
  intro s
  have hc := chronologicalSum_ae_tendsto (h.incrementMeasurable κ s)
    (fun k => (h.incrementMoments κ s k).1) (fun k => (h.incrementMoments κ s k).2.1)
    _ (h.incrementBudget κ s)
  filter_upwards [hc] with x hx
  obtain ⟨l, hl⟩ := hx
  exact ⟨⟨l, hl⟩, visitAverage_of_series _ (κ.property s) _ s _ hl⟩

end CQL.Probability
