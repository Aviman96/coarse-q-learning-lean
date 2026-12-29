module

public import CQL.Probability.EscapePathStep
public import CQL.Probability.CalendarTail

/-!
# Unweighted chronological variance in the retained sufficient coordinates

December 24, E.2(iii) and A.10. Orthogonality is across distinct dates
for each coordinate. No independence of choice and reward within a date
is needed. The bound counts the retained classes exactly once.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CQL.Probability

theorem norm_sq_le_pairedEnergy {I : Type*} [Fintype I] (z : Valuation I × Valuation I) :
    ‖z‖ ^ 2 ≤ pairedEnergy z := by
  have hp : 0 ≤ pairedEnergy z :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := Real.sq_sqrt hp
  exact ((sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _)).mpr
    (norm_le_of_pairedEnergy_le (Real.sqrt_nonneg _) he.ge)).trans_eq he

end CQL.Probability

namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {β : Sensitivity} {κ : Prior S}
  {v₀ : Valuation S} {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}

/-- The expected squared Euclidean norm of the raw noise sum through n dates
is bounded by n times the calendar budget, without a dimension factor. -/
theorem escapeNoise_energy (hs : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (e : D.ActiveClass ≃ Classes) (n : ℕ) :
    let Z := fun x => ∑ k ∈ Finset.range n, escapeNoise D e X β κ v₀ k x
    Integrable (fun x => pairedEnergy (Z x)) P ∧
      (∫ x, pairedEnergy (Z x) ∂P) ≤ (n : ℝ) * (1 + M₂) := by
  intro Z
  let u : Classes ⊕ Classes → ℕ → Ω → ℝ :=
    Sum.elim (fun i => choiceInnovation D X β κ v₀ (e.symm i))
      (fun i => rewardInnovation D X β κ v₀ (e.symm i))
  have hu (i : Classes ⊕ Classes) (k : ℕ) :
      Measurable[hs.filtration (k+1)] (u i k) ∧ MemLp (u i k) 2 P ∧
      (P[u i k | hs.filtration k] =ᵐ[P] 0) := by
    cases i with
    | inl s =>
      obtain ⟨ha,hb,hc,_⟩ := hs.choiceInnovation_moments k (e.symm s)
      exact ⟨ha,hb,hc⟩
    | inr s =>
      obtain ⟨ha,hb,hc,_⟩ := hs.rewardInnovation_moments hm k (e.symm s)
      exact ⟨ha,hb,hc⟩
  have he (k : ℕ) : (fun x => ∑ i, u i k x ^ 2) = calendarEnergy D X β κ v₀ k := by
    funext x
    simp only [u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact e.symm.sum_comp (fun i =>
      (choiceInnovation D X β κ v₀ i k x)^2 + (rewardInnovation D X β κ v₀ i k x)^2)
  have hb (k : ℕ) : (∫ x, (∑ i, u i k x ^ 2) ∂P) ≤ 1 + M₂ := by
    rw [he k, ← integral_condExp (hs.filtration.le k)]
    simpa using integral_mono_ae integrable_condExp (integrable_const (1+M₂))
      (hs.calendarEnergy_bound hm k).2
  have hZ (x : Ω) : pairedEnergy (Z x) = ∑ i, chronologicalSum (u i) n x ^ 2 := by
    simp only [pairedEnergy, Z, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, escapeNoise,
      chronologicalSum, u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
  have hi (i : Classes ⊕ Classes) : Integrable (fun x => chronologicalSum (u i) n x ^ 2) P :=
    (chronologicalSum_memLp (fun k => (hu i k).2.1) n).integrable_sq
  simp_rw [hZ]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hid (i : Classes ⊕ Classes) :
      (∫ x, chronologicalSum (u i) n x ^ 2 ∂P) =
      ∑ k ∈ Finset.range n, ∫ x, u i k x ^ 2 ∂P :=
    chronologicalSum_integral_sq (fun k => (hu i k).1) (fun k => (hu i k).2.1)
      (fun k => (hu i k).2.2) n
  simp_rw [hid]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (1 + M₂) := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact (integral_finsetSum _ (fun i _ => (hu i k).2.1.integrable_sq)).symm.trans_le (hb k)
    _ = _ := by simp [mul_add]

end CQL.Cycling.Robust
