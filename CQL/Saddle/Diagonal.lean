module

public import CQL.Saddle.Dominant
public import CQL.Critical.Propagation

/-!
# The spectral test passes generically on every singular fiber

Only one pivot is needed, and only its diagonal entry must be
nontrivial. The competition graph need not be connected.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Matrix
open scoped Matrix
variable {ι W : Type*} [Fintype ι] [DecidableEq ι] {A : W → Blocks ι}
    {x : Rows W ι} {i : ι}
open Set Filter MeasureTheory Module

variable {F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {L : Rows W ι → F}

theorem passes_ae (μ : Measure F) [μ.IsAddHaarMeasure]
    (hd : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (hc : ∀ x, AnalyticAt ℝ (rowsDet A) x)
    (ha : ∀ i j x, AnalyticAt ℝ (fun y => A y i j) x)
    (hl : ContDiff ℝ 1 L) :
    ∀ᵐ y ∂μ, ∀ i, (∃ w, A w i i ≠ 0) →
      ∀ x, L x = y → rowsDet A x = 0 → rowsDet A (write x i 0) ≠ 0 →
        test (matrixRows A x) ≠ 0 := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases hh : ∃ w, A w i i ≠ 0
  · obtain ⟨w,hw⟩ := hh
    have hu : ContDiff ℝ 1 (rowsDet A) :=
      contDiff_iff_contDiffAt.mpr fun x => (hc x).contDiffAt
    have hz := discarded μ hd (rowsDet_separate A) hu hl (cleared_analytic hc ha i)
      ⟨(w,0),distinguished hw⟩ (test_ignores A i)
    rw [ae_iff]
    refine measure_mono_null ?_ hz
    intro y hy
    by_contra hn
    apply hy
    intro _ x hx he hp
    exact test_ne (pass (i := i) he (fun h => hn ⟨x,⟨he,hp,h⟩,hx⟩))
  exact Eventually.of_forall fun _ h => (hh h).elim

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}

theorem generic_rows (hg : Depends T)
    (μ : Measure (Valuation S × Valuation S)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ x, scaleMap (evaluate T) x = p → rowsDet (stateMatrix (evaluate T)) x = 0 →
      test (matrixRows (stateMatrix (evaluate T)) x) ≠ 0 := by
  have hf : finrank ℝ (Rows (Plane S) S) = finrank ℝ (Valuation S × Valuation S) + 1 := by
    simp only [Rows,Plane,Valuation,finrank_prod,finrank_self]
    omega
  have hl : ContDiff ℝ 1 (scaleMap (evaluate T)) :=
    contDiff_iff_contDiffAt.mpr fun x => (analytic_scale (analytic_evaluate T) x).contDiffAt
  have ha := analytic_rows (analytic_evaluate T)
  filter_upwards [pivot_ae μ hf (rowsDet_separate _) (rowsDet_zero _) ha hl,
    passes_ae μ hf ha (analytic_entry T) hl] with p hp ht
  intro x hx hd
  obtain ⟨i,hi⟩ := hp x hx hd
  have hactive : Active T.support i := by
    by_contra hn
    exact hi ((inactive_reset hn x).trans hd)
  have he : Together T.support i i := by
    obtain ⟨ω,_,hω,_⟩ := hactive
    exact ⟨ω,hω,hω⟩
  exact ht i (hg i i hactive he) x hx hd hi

end CQL.Saddle
