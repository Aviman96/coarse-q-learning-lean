module

public import CQL.Probability.IPWCalendar
public import CQL.Probability.IPWTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous pathwise estimates for (A.12)

The finite label set allows one event on which all the chronological
series converge, with all integer localizations at once. The estimate
remains in the relative interior on the actual retained label set.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity)
variable (ℓ v₀ : Valuation S) (x : Ω)

def V (k : ℕ) : Valuation D.ActiveClass := D.restrictValuation (value X ℓ v₀ k x)
def Z (k : ℕ) : Valuation D.ActiveClass := D.restrictValuation (estimate X ℓ k x)

theorem interior (hℓ : D.restrictValuation ℓ ∈ positiveSimplex D.ActiveClass)
    (hx : ∀ k, X.choice k x ∈ D.activeLabels) (k : ℕ) :
    Z D X ℓ x k ∈ positiveSimplex D.ActiveClass := by
  induction k with
  | zero => exact hℓ
  | succ k ih =>
    let c : D.ActiveClass := ⟨X.choice k x, hx k⟩
    have step (s : D.ActiveClass) :
        Z D X ℓ x (k+1) s = (1 - fast k) * Z D X ℓ x k s +
          fast k * (if c = s then 1 else 0) := by
      change estimate X ℓ (k+1) x s.val = (1-fast k) * estimate X ℓ k x s.val + _
      rw [estimate_step]
      simp only [choiceIndicator, visitIndicator, c, Subtype.ext_iff]
      ring
    constructor
    · intro s
      rw [step]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (fast_lt k)) (ih.1 s))
        (mul_nonneg (fast_pos k).le (by split <;> norm_num))
    · simp_rw [step]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih.2]
      simp

structure Good : Prop where
  active : ∀ k, X.choice k x ∈ D.activeLabels
  arm : ∀ s, Series (fun k => weight X ℓ k x s * choiceIndicator X k s x *
      (reward X k x - D.mean (X.arm k x)))
  menu : ∀ s, Series (fun k => fast k * (choiceIndicator X k s x -
        D.physicalPropensity β (value X ℓ v₀ k x) s)) ∧
      Series (fun k => weight X ℓ k x s * (indicatedReward X k s x -
        D.physicalRewardMass β (value X ℓ v₀ k x) s)) ∧
      ∀ n : ℕ, Series (fun k => weight X ℓ k x s * clip n (value X ℓ v₀ k x s) *
        (choiceIndicator X k s x - D.physicalPropensity β (value X ℓ v₀ k x) s))

variable {D X β ℓ v₀ x}

theorem Sampling.good [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}
    (h : Sampling D R X P β ℓ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, Good D X β ℓ v₀ x := by
  filter_upwards [h.activeChoices, ae_all_iff.mpr (h.arm_series hm),
    ae_all_iff.mpr (h.preMenu_series hm)] with x h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

namespace Good
variable (h : Good D X β ℓ v₀ x)
include h

theorem bounded_tracking :
    ∃ B : ℝ, (∀ k, ‖value X ℓ v₀ k x‖ ≤ B) ∧ (∀ k, ‖V D X ℓ v₀ x k‖ ≤ B) ∧
      ∀ s, Tendsto (fun k => Z D X ℓ x k s -
        propensity D.reducedTree β (V D X ℓ v₀ x k) s) atTop (𝓝 0) := by
  let c (k : ℕ) (s : S) := weight X ℓ k x s * choiceIndicator X k s x
  have hc (k : ℕ) (s : S) : 0 ≤ c k s ∧ c k s ≤ scale k := by
    obtain ⟨hp, hb⟩ := weight_bounds X ℓ k x s
    by_cases hs : X.choice k x = s
    · simpa only [c, choiceIndicator, visitIndicator, ite_eq_left hs, mul_one] using And.intro hp.le hb
    · simp [c, choiceIndicator, visitIndicator, hs, (scale_pos k).le]
  obtain ⟨B, u, hB, hv, hu, hz, hi⟩ := corrected (fun k => value X ℓ v₀ k x) c
    (fun k => reward X k x) (fun k => D.mean (X.arm k x)) (norm_nonneg D.mean)
    (fun k => norm_le_pi_norm D.mean _) hc (fun k s => rfl) h.arm
  have bound (y : Valuation S) (b : ℝ) (hy : ‖y‖ ≤ b) : ‖D.restrictValuation y‖ ≤ b :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg y).trans hy)).mpr
      fun t => (norm_le_pi_norm y t.val).trans hy
  have hv' (k : ℕ) := bound _ _ (hv k)
  refine ⟨B, hv, hv', fun s => ?_⟩
  let U (k : ℕ) := D.restrictValuation (u k)
  refine fast_tracking D.reducedTree β (V D X ℓ v₀ x) U hB hv'
    (fun k => bound _ _ (hu k)) ?_ (fun k => bound _ _ (hi k)) s _
    (fun k => choiceIndicator X k s.val x) (fun k => estimate_step X ℓ k x s.val) ?_
  · exact tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mp hz t.val
  · simpa only [V, D.propensity_reduce, ObjectiveModel.restrictValuation] using (h.menu s.val).1

theorem eventual_floor :
    ∃ N : ℕ, ∀ k ≥ N, ∀ s : D.ActiveClass,
      cutoff k < Z D X ℓ x k s ∧ denom X ℓ k x s.val = Z D X ℓ x k s := by
  obtain ⟨B, _, hv, ht⟩ := h.bounded_tracking
  apply eventually_atTop.mp
  apply eventually_all.mpr
  intro s
  obtain ⟨a, _, ha⟩ := floor_inactive D.reducedTree β _ hv s _ (ht s)
  filter_upwards [ha] with k hk
  exact ⟨hk.2, max_eq_left hk.2.le⟩

end Good
end CQL.Probability.IPW
