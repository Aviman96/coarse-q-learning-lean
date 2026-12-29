module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Exponential

/-! # Resampling one of finitely many independent coordinates -/

@[expose] public section
noncomputable section
namespace CQL.RankingClocks
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]

def redraw (i : S) (z : ℝ × (S → ℝ)) (j : S) := if j = i then z.1 else z.2 j

omit [Fintype S] in
theorem measurable_redraw (i : S) : Measurable (redraw i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · simpa only [redraw,ite_eq_left h] using
      (measurable_fst : Measurable (fun z : ℝ × (S → ℝ) => z.1))
  · simp only [redraw,ite_eq_right h]
    exact (measurable_pi_apply j).comp measurable_snd

theorem redraw_preimage (s : S → Set ℝ) (i : S) :
    redraw i ⁻¹' (univ.pi s) =
      s i ×ˢ ((↑(Finset.univ.erase i) : Set S).pi s) := by
  ext z
  constructor
  · intro h
    refine ⟨?_,fun j hj => ?_⟩
    · simpa [redraw] using h i (mem_univ i)
    · have hji := (Finset.mem_erase.mp hj).1
      simpa [redraw,hji] using h j (mem_univ j)
  · rintro ⟨ht,hz⟩ j _
    by_cases hj : j = i
    · subst j
      simpa [redraw] using ht
    · simpa [redraw,hj] using hz j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)

theorem redraw_law (μ : S → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : S) :
    Measure.pi μ = ((μ i).prod (Measure.pi μ)).map (redraw i) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_redraw i) (MeasurableSet.univ_pi hs),
    redraw_preimage,Measure.prod_prod,Measure.pi_pi_finset]
  exact Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i)

/-- The first coordinate to ring in a menu must beat each rival strictly. -/
def wins (m : Finset S) (i : S) : Set (S → ℝ) :=
  {x | ∀ j ∈ m.erase i, x i < x j}

theorem measurable_wins (m : Finset S) (i : S) : MeasurableSet (wins m i) := by
  simp only [wins,ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

omit [Fintype S] in
theorem redraw_wins (m : Finset S) (i : S) (t : ℝ) :
    (Prod.mk t) ⁻¹' (redraw i ⁻¹' wins m i) =
      (↑(m.erase i) : Set S).pi (fun _ => Ioi t) := by
  ext x
  change (∀ j ∈ m.erase i, redraw i (t,x) i < redraw i (t,x) j) ↔
    (∀ j ∈ m.erase i, t < x j)
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  simp [redraw,(Finset.mem_erase.mp hj).1]

theorem win_integral (μ : S → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Finset S) (i : S) :
    Measure.pi μ (wins m i) = ∫⁻ t, (∏ j ∈ m.erase i, μ j (Ioi t)) ∂μ i := by
  conv_lhs => rw [redraw_law μ i]
  rw [Measure.map_apply (measurable_redraw i) (measurable_wins m i),
    Measure.prod_apply ((measurable_wins m i).preimage (measurable_redraw i))]
  simp only [redraw_wins,Measure.pi_pi_finset]

end CQL.RankingClocks
