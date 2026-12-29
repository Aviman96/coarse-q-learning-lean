module

public import CQL.Embedding.Recursion
public import CQL.Embedding.Limits
public import CQL.Probability.CalendarCalibration

/-!
# Asymptotic frequencies and values outside the three-class recursion

The strong law for physical menus gives both the density of retained
dates and each additional coordinate's frequency. Conditional rewards
on singleton dates are constant, so any positive prior washes out.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace CQL.Embedding
open Cycling Probability

theorem Objective.row_expectation {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (f : PhysicalMenu (Objective.Arms T) → ℝ) :
    ∑ ψ, (Objective.canonical T).mass ψ * f ψ =
      ∑ ω, T.parameters.mass ω * f (Objective.row T ω) := by
  change ∑ ψ, Objective.mass T ψ * f ψ = _
  simp only [Objective.mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

open scoped Classical in
theorem physical_probability {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (D : ObjectiveModel A S) (B : Set (PhysicalMenu A)) :
    physicalMenuLaw D B = ENNReal.ofReal (∑ ψ, D.mass ψ * (if ψ ∈ B then (1:ℝ) else 0)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun ψ _ =>
    mul_nonneg (D.mass_nonneg ψ) (ite_nonneg zero_le_one le_rfl))]
  simp only [physicalMenuLaw, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ψ _
  by_cases h : ψ ∈ B <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, h]

variable {k : ℕ} (p : Table k)

open scoped Classical in
theorem core_expectation :
    ∑ ψ, (Objective.canonical (enlarged p)).mass ψ *
      (if ψ ∈ coreMenus p then (1:ℝ) else 0) = mass p := by
  rw [Objective.row_expectation]
  change ∑ ω : Menu (fixed k), p.mass ω *
    (if Objective.row (enlarged p) ω ∈ coreMenus p then (1:ℝ) else 0) = _
  rw [split_sum]
  simp [mass]

theorem core_probability :
    physicalMenuLaw (A := Cell k) (Objective.canonical (enlarged p)) (coreMenus p) =
      ENNReal.ofReal (mass p) := by
  classical
  have he : ∑ ψ : PhysicalMenu (Cell k), (Objective.canonical (enlarged p)).mass ψ *
      (if ψ ∈ coreMenus p then (1:ℝ) else 0) = mass p := core_expectation p
  rw [← he]
  exact physical_probability (A := Cell k) (Objective.canonical (enlarged p)) (coreMenus p)

variable {p} {Ω : Type*} {X : PhysicalDraws Ω k} {x : Ω}

theorem solo_choice (hx : Objective.Explained (enlarged p) X x) (t : ℕ) (j : Fin k) :
    X.choice t x = .inr j ↔ X.menu t x = Objective.row (enlarged p) (solo j) := by
  have he : X.menu t x = Objective.row (enlarged p) (solo j) ↔ (X.arm t x).1 = solo j := by
    rw [(hx t).1]
    exact (Objective.row_injective (enlarged p)).eq_iff
  rw [he, (hx t).2.1]
  change (X.arm t x).2.val = .inr j ↔ _
  rcases cell_cases (X.arm t x) with ⟨i,hi⟩ | ⟨l,hl⟩
  · rw [hi]
    exact iff_of_false (fun h => by cases h) (leftRow_ne_solo i.1 j)
  · rw [hl]
    change Sum.inr l = (Sum.inr j : Labels k) ↔ rowEquiv k (.inr l) = rowEquiv k (.inr j)
    rw [(rowEquiv k).injective.eq_iff, Sum.inr.injEq, Sum.inr.injEq]

theorem solo_reward (hx : Objective.Explained (enlarged p) X x) (t : ℕ) (j : Fin k) :
    visitIndicator (fun u => X.choice u x) t (.inr j) * reward X t x =
      visitIndicator (fun u => X.choice u x) t (.inr j) * prize p j := by
  by_cases h : X.choice t x = .inr j
  · have ha := (Objective.arm_iff (enlarged p) (soloCell j) X hx t).mpr
      ⟨(solo_choice hx t j).mp h,h⟩
    exact congrArg (_ * ·) ((hx t).2.2.trans (congrArg p.payoff ha))
  · simp [visitIndicator, h]

variable [MeasurableSpace Ω] [MeasurableSpace (Cell k)] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior (Labels k)} {v₀ : Valuation (Labels k)}
  (hs : ObjectiveSampling (A := Cell k) (Objective.canonical (enlarged p)) (Objective.rewards (enlarged p))
    X P β κ v₀)
include hs

theorem sample_explained : ∀ᵐ x ∂P, Objective.Explained (enlarged p) X x := by
  let : MeasurableSpace (Objective.Arms (enlarged p)) := ‹MeasurableSpace (Cell k)›
  exact Objective.explained (enlarged p) hs

theorem core_density :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (coreCount X n x : ℝ) / n) atTop (𝓝 (mass p)) := by
  classical
  have hm := hs.menu_average (fun ψ => if ψ ∈ coreMenus p then 1 else 0)
  have he : ∑ ψ : PhysicalMenu (Cell k), (Objective.canonical (enlarged p)).mass ψ *
      (if ψ ∈ coreMenus p then (1:ℝ) else 0) = mass p := core_expectation p
  rw [← he]
  filter_upwards [hm, sample_explained hs] with x h hx
  refine h.congr' (.of_forall fun n => ?_)
  simp only [coreCount, Calendar.before, Calendar.count, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, date_is_core hx]

theorem core_unbounded : ∀ᵐ x ∂P, Tendsto (fun n => coreCount X n x) atTop atTop := by
  filter_upwards [core_density hs] with x hx
  have hp := mass_pos p
  have hc : ∀ᶠ n : ℕ in atTop, mass p / 2 * n ≤ (coreCount X n x : ℝ) := by
    filter_upwards [hx.eventually_const_lt (half_lt_self hp), eventually_gt_atTop 0] with n hn h
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr h)).mp hn).le
  have hr := tendsto_atTop_mono' atTop hc (Tendsto.const_mul_atTop (half_pos hp)
    tendsto_natCast_atTop_atTop)
  exact tendsto_atTop.mpr fun m => (hr.eventually_ge_atTop (m:ℝ)).mono fun n hn =>
    Nat.cast_le.mp hn

theorem solo_density (j : Fin k) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ =>
      (visitsBefore (fun u => X.choice u x) n (.inr j) : ℝ) / n) atTop (𝓝 (weight p j)) := by
  let ψ : PhysicalMenu (Cell k) := Objective.row (enlarged p) (solo j)
  have hm := hs.menu_average (fun a => if a = ψ then 1 else 0)
  have he : (Objective.canonical (enlarged p)).mass ψ = weight p j :=
    Objective.mass_row (enlarged p) (solo j)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    he] at hm
  filter_upwards [hm, sample_explained hs] with x h hx
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [visitsBefore_eq_sum_indicator]
  apply congrArg (· / (n:ℝ))
  apply Finset.sum_congr rfl
  intro u _
  change (if X.menu u x = ψ then (1:ℝ) else 0) = if X.choice u x = .inr j then 1 else 0
  by_cases hh : X.choice u x = .inr j
  · exact (ite_eq_left ((solo_choice hx u j).mp hh)).trans (ite_eq_left hh).symm
  · exact (ite_eq_right (mt (solo_choice hx u j).mpr hh)).trans (ite_eq_right hh).symm

theorem observed_extras :
    ∀ᵐ x ∂P, ExtraLimits p (observedPair X κ v₀ x) atTop := by
  filter_upwards [sample_explained hs, core_density hs,
    ae_all_iff.mpr (solo_density hs)] with x hx hc hj
  constructor
  · simp only [core_total κ v₀ hx]
    exact calendar_prior_ratio _ _ hc
  intro j
  have hf := calendar_prior_ratio (κ.val (.inr j)) (priorMass κ) (hj j)
  refine ⟨hf, ?_⟩
  have hr := calendar_prior_ratio (κ.val (.inr j) * v₀ (.inr j)) (priorMass κ)
    (f := fun n => (visitsBefore (fun u => X.choice u x) n (.inr j) : ℝ) * prize p j)
    (l := weight p j * prize p j) (by
      simpa only [div_mul_eq_mul_div] using (hj j).mul_const (prize p j))
  have hv := hr.div hf (weight_pos p j).ne'
  rw [mul_div_cancel_left₀ _ (weight_pos p j).ne'] at hv
  refine hv.congr' (.of_forall fun n => ?_)
  simp only [Pi.div_apply, observedPair, pathValue, learningValuation_eq_sampleAverage,
    div_div_div_cancel_right₀ (priorMass_add_time_pos κ n).ne', solo_reward hx,
    ← Finset.sum_mul, ← visitsBefore_eq_sum_indicator]

end CQL.Embedding
