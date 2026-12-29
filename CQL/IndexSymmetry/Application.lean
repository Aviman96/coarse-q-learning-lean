module

public import CQL.IndexSymmetry.Reflection
public import CQL.IndexSymmetry.Replacement

/-! # A singular zero with a locally symmetric comparison map -/

@[expose] public section
noncomputable section
namespace CQL.IndexSymmetry
open CQL.Orientation Degree Filter Metric
open scoped ContDiff Topology

theorem index_zero_of_comparison {ι : Type*} [Fintype ι] {H F : Space ι → Space ι}
    {p : Space ι} (R : Reversal p) (hh : Admissible H) (hf : ContDiff ℝ ∞ F)
    (hp : H p = 0) (hfp : F p = 0) (hs : LocalSeparation F H p)
    (he : ∀ᶠ x in 𝓝 p, F (R.map x) = F x) : index H p = 0 := by
  obtain ⟨G,hg,⟨r,hr,ha⟩,heq,hi⟩ := replace_local hh hf hp hfp hs
  have hc : Tendsto R.map (𝓝 p) (𝓝 p) := by
    have hh' : R.map p = p := dist_eq_zero.mp ((R.distance p).trans (dist_self p))
    simpa only [hh'] using (R.smooth.continuous.continuousAt (x := p)).tendsto
  rw [hi]
  apply index_zero R hg hr ha
  filter_upwards [he,heq,hc.eventually heq] with x h₁ h₂ h₃
  exact h₃.trans (h₁.trans h₂.symm)

end CQL.IndexSymmetry
