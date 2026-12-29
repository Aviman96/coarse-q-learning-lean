module

public import CQL.Projection.Barrier
public import CQL.Projection.GateJacobian
public import CQL.Projection.SardBoundary

/-!
# Transversality for the auxiliary cut

Both regularity and disjointness of the two faces are obtained by
choosing the target in a dense set in the full enlarged space.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {F : Up ι → Space ι} {H : Up ι → ℝ}

def GoodCut (i : ι) (K : Up ι → ℝ) (G : Up ι → Space ι) : Prop :=
  ∀ z, K z = 0 → G z = 0 → level i z ≠ 0 ∧ jac (sectionMap K G) z ≠ 0

theorem cut_target (i : ι) (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (s : ℝ) {p : Up ι → Prop} (hp : ∀ᶠ u in 𝓝 0, p u) :
    ∃ u : Up ι, 0 < u none ∧ p u ∧
      GoodCut i (barrier H s (u none)) (fun z => F z - tail u) := by
  let L := ratio H s
  have hL : ContDiff ℝ ∞ L := ratio_smooth hH s
  have h : ContDiff ℝ ∞ (sectionMap L F) := stack_smooth hL hF
  obtain ⟨u,hu,hu',hr,ho⟩ := positive_target i h hp
  refine ⟨u,hu,hu',fun z hz hf => ?_⟩
  have he : sectionMap L F z = u := by
    change stack (ratio H s z) (F z) = u
    rw [barrier_zero.mp hz, sub_eq_zero.mp hf, stack_eta]
  have hk := barrier_smooth hH s (u none)
  refine ⟨ho z he, ?_⟩
  rw [translate_section hk hF,scale_section hL hk hF (barrier_deriv hH hz)]
  exact mul_ne_zero (cutWeight_pos H z).ne' (hr z he)

end CQL.Projection
