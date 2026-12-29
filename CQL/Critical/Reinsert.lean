module

public import CQL.Critical.Removal

/-!
# A second scalar condition on the singular locus

Resetting one row to zero gives its principal cofactor. If this
cofactor is nonzero, solve the determinant equation in that row.
The recovered map is smooth where its denominator is nonzero.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {W ι F : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {D q : Rows W ι → ℝ} {L : Rows W ι → F} {i j : ι}

theorem discarded (μ : Measure F) [μ.IsAddHaarMeasure]
    (hd : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    (hs : Separate D) (hc : ContDiff ℝ 1 D) (hl : ContDiff ℝ 1 L)
    (hq : ∀ x, AnalyticAt ℝ q x) (ha : ∃ a, q a ≠ 0) (hi : Ignores q (axis W i)) :
    μ (L '' {x | D x = 0 ∧ D (write x i 0) ≠ 0 ∧ q x = 0}) = 0 := by
  let s : Finset ι := {i}
  have hm : i ∈ s := Finset.mem_singleton_self _
  let G := L ∘ restore D s i i
  have he (x : Rows W ι) (t : ℝ) : G (write x i t) = G x := by
    simp only [G,comp_apply,restore_write_left hm]
  have hg : ContDiffOn ℝ 1 G (patch D s i i) :=
    hl.comp_contDiffOn (restore_smooth hc s i i)
  apply measure_mono_null _ (remove_null μ hd (patch_open hc s i i) hg hq ha hi he)
  rintro y ⟨x,⟨hx,hx',hq'⟩,rfl⟩
  have hf : Face D s x := by
    refine ⟨by simpa only [s,wipe_singleton] using hx',?_⟩
    intro k hk
    have hh : k = i := Finset.mem_singleton.mp hk
    subst k
    simpa only [s,Finset.erase_singleton,wipe_empty] using hx
  obtain ⟨hp,hr⟩ := hf.restore hs hm hm
  exact ⟨x,⟨hp,hq'⟩,by rw [show G x = L (restore D s i i x) from rfl,hr]⟩

end CQL.Critical
