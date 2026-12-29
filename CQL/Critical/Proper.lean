module

public import CQL.Critical.Removal

/-!
# Proper scalar analytic equations have null zero sets

Take the projection forgetting one auxiliary scalar. The test itself
is independent of that scalar, so the countable regular cover gives
a null image. The witness may be anywhere, including in dimension zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory Module
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f g : F → ℝ} {a b : F}

omit [FiniteDimensional ℝ F] in
theorem simultaneous (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x)
    (ha : f a ≠ 0) (hb : g b ≠ 0) : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  by_contra hn
  have he : AnalyticOnNhd ℝ g univ := fun y _ => hg y
  have hz : g =ᶠ[𝓝 a] 0 := by
    filter_upwards [(hf a).continuousAt.eventually_ne ha] with y hy
    exact Classical.byContradiction fun h => hn ⟨y,hy,h⟩
  exact hb (he.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ a) hz (mem_univ b))

variable [MeasurableSpace F] [BorelSpace F]

theorem proper_ae (μ : Measure F) [μ.IsAddHaarMeasure]
    (hf : ∀ x, AnalyticAt ℝ f x) (ha : f a ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  let L : Rows F Unit → F := Prod.fst
  let q : Rows F Unit → ℝ := f ∘ L
  have hdim : finrank ℝ (Rows F Unit) = finrank ℝ F + 1 := by
    simp [Rows,finrank_prod]
  have hi : Ignores q (axis F ()) := by
    intro x t
    rw [slide]
    rfl
  have hq : ∀ x, AnalyticAt ℝ q x := fun x => (hf _).comp analyticAt_fst
  have hz := remove_null (L := L) μ hdim isOpen_univ contDiff_fst.contDiffOn hq
    ⟨(a,0),ha⟩ hi (fun _ _ => rfl)
  rw [ae_iff]
  refine measure_mono_null ?_ hz
  intro x hx
  exact ⟨(x,0),⟨mem_univ _,Classical.byContradiction hx⟩,rfl⟩

end CQL.Critical
