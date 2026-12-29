module

public import CQL.Degree.Persistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing indices by replacing the residual locally

The comparison map need only be smooth. It can have unbounded displacement
away from the center. A cutoff retains the global bound on displacement and
a uniform comparison on the original closed ball.
-/

@[expose] public section
noncomputable section
namespace CQL.IndexSymmetry
open CQL.Orientation Degree Filter Metric Set
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] {H F : Space ι → Space ι} {p : Space ι} {r : ℝ}

theorem close_index (hh : Admissible H) (hr : 0 < r) (ha : Alone H p r) :
    ∃ ε > 0, ∀ {G}, Admissible G → Alone G p r → Close G H p r ε →
      index H p = index G p := by
  obtain ⟨ε,hε,he⟩ := index_certificate hh hr ha
  refine ⟨ε/2,by positivity,?_⟩
  intro G hg hu hc
  obtain ⟨δ,hδ,hd⟩ := index_certificate hg hr hu
  obtain ⟨b,hb,hb'⟩ := hg.regular (lt_min hδ (half_pos hε))
  rw [← hd hb' (close_shifted G p r (lt_min_iff.mp hb).1)]
  symm
  apply he hb'
  intro x hx
  have ht := close_shifted G p r (lt_min_iff.mp hb).2 x hx
  have hl := hc x hx
  calc
    _ ≤ ‖shifted G b x - G x‖ + ‖G x - H x‖ := by
      simpa only [dist_eq_norm] using dist_triangle (shifted G b x) (G x) (H x)
    _ < ε := by linarith

theorem admissible_blend (hh : Admissible H) (hf : ContDiff ℝ ∞ F) (hr : 0 < r) :
    Admissible (blend F H p r) := by
  have hs : ContDiff ℝ ∞ (blend F H p r) :=
    hh.smooth.add ((window_smooth p r).smul (hf.sub hh.smooth))
  obtain ⟨b,hb⟩ := hh.bound
  obtain ⟨c,hc⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    (f := fun x => x - blend F H p r x) (continuous_id.sub hs.continuous).continuousOn
  refine ⟨hs,max b c,fun x => ?_⟩
  by_cases hx : dist x p ≤ r
  · exact (hc x (mem_closedBall.mpr hx)).trans (le_max_right _ _)
  · rw [(blend_outer F H hr (lt_of_not_ge hx)).self_of_nhds]
    exact (hb x).trans (le_max_left _ _)

/-- Isolate the same zero throughout the interpolation only in a neighborhood
of p. The actual change of map takes place in a smaller neighborhood. -/
def LocalSeparation (F H : Space ι → Space ι) (p : Space ι) : Prop :=
  ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, H x + t • (F x - H x) = 0 → x = p

theorem replace_local (hh : Admissible H) (hf : ContDiff ℝ ∞ F) (hp : H p = 0)
    (hfp : F p = 0) (hs : LocalSeparation F H p) :
    ∃ G, Admissible G ∧ (∃ r > 0, Alone G p r) ∧ G =ᶠ[𝓝 p] F ∧ index H p = index G p := by
  obtain ⟨r,hr,hx⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have ha : Alone H p r := by
    intro x h h₀
    exact hx h 0 ⟨le_rfl,zero_le_one⟩ (by simp [h₀])
  obtain ⟨ε,hε,he⟩ := close_index hh hr ha
  have ht : ∀ᶠ x in 𝓝 p, ‖F x - H x‖ < ε :=
    (hf.continuous.sub hh.smooth.continuous).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa [hp,hfp] using hε))
  obtain ⟨a,hat,hl⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have hg : Admissible (blend F H p a) := admissible_blend hh hf hat
  have hu : Alone (blend F H p a) p r := by
    intro x h
    exact hx h (window p a x) (cutoff_mem 2 _)
  refine ⟨_,hg,⟨r,hr,hu⟩,blend_inner F H hat (by simpa using half_pos hat),he hg hu ?_⟩
  intro x _
  by_cases hd : dist x p ≤ a
  · rw [blend,add_sub_cancel_left]
    exact lt_of_le_of_lt (norm_smul_le _ _) (lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (window_norm ..)) (hl (mem_closedBall.mpr hd)))
  · rw [(blend_outer F H hat (lt_of_not_ge hd)).self_of_nhds,sub_self,norm_zero]
    exact hε

end CQL.IndexSymmetry
