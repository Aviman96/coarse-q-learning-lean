module

public import CQL.Probability.BonusCalendar
public import CQL.Probability.HarmonicInterpolation

/-!
# Bounded scores and sampling with bonuses

December 24, A.11 (physical page 60, lines 2686–2691).
The raw visit law gives a bound before any sampling floor is used. A
calendar law at the resulting scores then gives a floor on the retained
frequencies, with the original retained prior mass.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace CQL.Probability.VanishingBonuses

/-- A positive propensity floor on one path and its calendar error suffice.
The early dates are controlled by the strictly positive prior. -/
private theorem frequencyFloor {I : Type*} [DecidableEq I] (c : ℕ → I) (s : I)
    (m : ℕ → ℝ) {κ χ d : ℝ} (hκ : 0 < κ) (hχ : 0 < χ)
    (hd : 0 < d) (hm : ∀ j, d ≤ m j)
    (hc : CalendarLimits χ (fun j => visitIndicator c j s - m j)) :
    ∃ r > 0, ∀ n : ℕ, r ≤ (κ + (visitsBefore c n s : ℝ)) / (χ+n) := by
  let a := min d (κ / χ)
  have ha : 0 < a := lt_min hd (div_pos hκ hχ)
  have hprior : a * χ ≤ κ := (le_div_iff₀ hχ).mp (min_le_right _ _)
  have err := hc.2.2.2.eventually_const_lt (show -(a/2) < 0 by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp err
  have pos (n : ℕ) : 0 < χ + n := add_pos_of_pos_of_nonneg hχ (Nat.cast_nonneg n)
  refine ⟨min (a/2) (κ/(χ+N)),lt_min (half_pos ha) (div_pos hκ (pos N)),fun n => ?_⟩
  rcases le_total N n with hn|hn
  · have hsum : (n : ℝ) * a ≤ ∑ j ∈ Finset.range n, m j := by
      simpa using Finset.sum_le_sum (s := Finset.range n)
        (fun j _ => (show a ≤ d from min_le_left _ _).trans (hm j))
    have hdiff := (lt_div_iff₀ (pos n)).mp (hN n hn)
    rw [Finset.sum_sub_distrib, ← visitsBefore_eq_sum_indicator] at hdiff
    refine (min_le_left _ _).trans ((le_div_iff₀ (pos n)).mpr ?_)
    linarith
  · refine (min_le_right _ _).trans ?_
    exact div_le_div₀ (add_nonneg hκ.le (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (pos n)
      (add_le_add_right (Nat.cast_le.mpr hn) _)

/-- The compact set uses the relative simplex. Its coordinate floors and
valuation bound are allowed to depend on the entire sample path. -/
private theorem compactOfBounds {I : Type*} [Fintype I] (hi : Nonempty I)
    (z : ℕ → Valuation I × Valuation I) {B : ℝ}
    (hv : ∀ n, ‖(z n).1‖ ≤ B) (hs : ∀ n, (z n).2 ∈ positiveSimplex I)
    (hf : ∀ s, ∃ d > 0, ∀ n, d ≤ (z n).2 s) :
    0 < liminf (fun n => minimumCoordinate hi (z n).2) atTop ∧
    ∃ K : Set (Valuation I × Valuation I), IsCompact K ∧ Convex ℝ K ∧
      K ⊆ jointStateDomain I ∧ ∀ n, z n ∈ K := by
  let := hi
  choose d hd hl using hf
  have hu (n : ℕ) (s : I) : (z n).2 s ≤ 1 :=
    (Finset.single_le_sum (fun i _ => ((hs n).1 i).le) (Finset.mem_univ s)).trans_eq (hs n).2
  constructor
  · have hpos : 0 < minimumCoordinate hi d :=
      (Finset.lt_inf'_iff (f := d) Finset.univ_nonempty).mpr (fun s _ => hd s)
    refine hpos.trans_le (le_liminf_of_le ?_ ?_)
    · let i := Classical.choice hi
      exact isCoboundedUnder_ge_of_eventually_le atTop
        (.of_forall fun n => (Finset.inf'_le (z n).2 (Finset.mem_univ i)).trans (hu n i))
    · exact .of_forall fun n => Finset.le_inf' Finset.univ_nonempty (z n).2
        fun i _ => (Finset.inf'_le d (Finset.mem_univ i)).trans (hl i n)
  · let J := Icc d (fun _ => (1:ℝ)) ∩ {q : Valuation I | ∑ s, q s = 1}
    have hJ : IsCompact J := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
    have cv : Convex ℝ J := by
      apply (convex_Icc _ _).inter
      intro p hp q hq a b _ _ hab
      change (∑ s, (a*p s+b*q s)) = 1
      change (∑ s, p s) = 1 at hp
      change (∑ s, q s) = 1 at hq
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,hp,hq,mul_one,hab]
    refine ⟨Metric.closedBall (0 : Valuation I) B ×ˢ J, (isCompact_closedBall _ _).prod hJ,
      (convex_closedBall _ _).prod cv,
      fun q hq => ⟨mem_univ _,fun s => (hd s).trans_le (hq.2.1.1 s),hq.2.2⟩, ?_⟩
    exact fun n => ⟨by simpa using hv n,⟨fun s => hl s n,hu n⟩,(hs n).2⟩

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

def state (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (b : ℕ → Ω → Valuation D.ActiveClass) (x : Ω) (k : ℕ) :=
  (D.restrictValuation (value D X κ v₀ b k x), retainedFrequency D κ X k x)

variable {D : ObjectiveModel A S} {X : Draws Ω A S} {κ : Prior S} {v₀ : Valuation S}
variable {b : ℕ → Ω → Valuation D.ActiveClass}

theorem credit_bound (k : ℕ) (x : Ω) : |credit D X b k x| ≤ ‖b k x‖ := by
  unfold credit
  split
  · rename_i h
    exact norm_le_pi_norm (b k x) ⟨X.choice k x,h⟩
  · rw [abs_zero]
    exact norm_nonneg _

namespace Sampling

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {β : Sensitivity} {M₂ : ℝ}
variable (h : Sampling D R X P β κ v₀ b)
include h

/-- On a fixed path put the realized credit in both the target and its
comparison sequence. Their difference is the original raw innovation.
The visit bound explicitly handles schedules with only finitely many visits. -/
theorem bounded (hm : RewardMoments D R M₂)
    (hv : ∀ᵐ x ∂P, Tendsto (fun k => ‖b k x‖) atTop (𝓝 0)) :
    ∀ᵐ x ∂P, ∃ B : ℝ, ∀ k, ‖value D X κ v₀ b k x‖ ≤ B := by
  filter_upwards [adaptiveVisitLaw (h.adaptiveMoments hm) κ,hv] with x hx hbx
  obtain ⟨C,hC⟩ := hbx.bddAbove_range
  have hc (j : ℕ) : |credit D X b j x| ≤ C :=
    (credit_bound j x).trans (hC ⟨j,rfl⟩)
  have pos : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have coord (s : S) : ∃ B : ℝ, ∀ k, |value D X κ v₀ b k x s| ≤ B := by
    refine valuation_bound_of_visit_average κ v₀ (fun j => X.choice j x)
      (fun j => reward X j x + credit D X b j x)
      (fun j => D.mean (X.arm j x) + credit D X b j x) s
      (|v₀ s| + (‖D.mean‖ + C)) (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) pos))
      (fun j => (abs_add_le _ _).trans ((add_le_add (norm_le_pi_norm D.mean _) (hc j)).trans
        (le_add_of_nonneg_left (abs_nonneg _)))) ?_
    simpa only [add_sub_add_right_eq_sub] using (hx s).2
  choose B hB using coord
  have hpos (s : S) : 0 ≤ B s := (abs_nonneg _).trans (hB s 0)
  refine ⟨∑ s, B s, fun k => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => hpos s)).2 ?_⟩
  exact fun s => (hB s k).trans (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ s))

/-- The probability-one bounds localize the entire path in a compact convex
subset of the joint domain, with the exact retained prior denominator. -/
theorem boundedSampling (hm : RewardMoments D R M₂)
    (hb : ∀ k, Measurable[beforeMenu X k] (b k))
    (hv : ∀ᵐ x ∂P, Tendsto (fun k => ‖b k x‖) atTop (𝓝 0)) :
    ∀ᵐ x ∂P,
      (∃ B : ℝ, ∀ k, ‖D.restrictValuation (value D X κ v₀ b k x)‖ ≤ B) ∧
      0 < liminf (fun k => minimumCoordinate D.reducedSupport.nonempty_class
        (retainedFrequency D κ X k x)) atTop ∧
      ∃ K : Set (Valuation D.ActiveClass × Valuation D.ActiveClass), IsCompact K ∧
        Convex ℝ K ∧ K ⊆ jointStateDomain D.ActiveClass ∧ ∀ n, state D X κ v₀ b x n ∈ K := by
  let := D.reducedSupport.nonempty_class
  have hχ := priorMass_pos (retainedPrior D κ)
  filter_upwards [h.activeChoices hb,h.bounded hm hv,h.calendar hb hm _ hχ.le] with x hc hB ha
  obtain ⟨B,hfull⟩ := hB
  have hbound (n : ℕ) : ‖D.restrictValuation (value D X κ v₀ b n x)‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hfull n))).mpr
      fun s => (norm_le_pi_norm _ s.val).trans (hfull n)
  refine ⟨⟨B,hbound⟩,compactOfBounds D.reducedSupport.nonempty_class (state D X κ v₀ b x)
    hbound (retainedFrequency_mem_simplex hc) ?_⟩
  intro s
  have lower (n : ℕ) := physicalPropensity_lower D β _ B (hbound n) s
  exact frequencyFloor (fun j => X.choice j x) s.val
    (fun j => D.physicalPropensity β (value D X κ v₀ b j x) s.val)
    (κ.property s.val) hχ (lower 0).1 (fun n => (lower n).2) (ha s.val).1

end Sampling

end CQL.Probability.VanishingBonuses
