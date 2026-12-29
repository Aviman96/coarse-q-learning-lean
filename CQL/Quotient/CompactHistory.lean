module

public import CQL.Math.ContainedFlow
public import CQL.Math.APTInvariance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Invariant history from compact containment

A reusable justification of the invariant-history step of the planar
argument in E.5, December 24, p. 102. Local C¹ regularity on a compact
set containing the forward orbit suffices. A cutoff in a neighborhood
of this set gives a complete forward semiflow. Its restriction to the
omega-limit solves the original equation.
-/

@[expose] public section

noncomputable section

open Set Filter CQL.Persistence
open scoped Topology

namespace CQL.PlanarLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {D : Set E} {γ : ℝ → E}

/-- A local C¹ field can be extended from any compact part of its domain
to a globally C¹ field vanishing outside a larger compact set. -/
theorem compact_extension (hD : IsCompact D) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) :
    ∃ (K : Set E) (G : E → E), IsCompact K ∧ D ⊆ K ∧ ContDiff ℝ 1 G ∧
      EqOn G F D ∧ ∀ x ∉ K, G x = 0 := by
  let U := {x | ContDiffAt ℝ 1 F x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hx =>
    (show ContDiffAt ℝ 1 F _ from hx).eventually (by simp)
  obtain ⟨K,hK,hs,hh⟩ := exists_compact_between hD ho (fun x hx => hf x hx)
  obtain ⟨f,hsf,hf',hnf⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := 1)
  obtain ⟨g,hsg,hg',hng⟩ := hD.isClosed.isOpen_compl.exists_contDiff_support_eq (n := 1)
  have he (x) (hx : x ∈ D) : f x ≠ 0 ∧ g x = 0 := by
    rw [← Function.mem_support, ← Function.notMem_support, hsf, hsg]
    exact ⟨hs hx,not_not.mpr hx⟩
  have hn (x) : f x + g x ≠ 0 := by
    by_cases hx : x ∈ D
    · simpa only [(he x hx).2, add_zero] using (he x hx).1
    · have hp : g x ≠ 0 := by rw [← Function.mem_support,hsg]; exact hx
      exact (add_pos_of_nonneg_of_pos (hnf (mem_range_self x)).1
        (lt_of_le_of_ne (hng (mem_range_self x)).1 hp.symm)).ne'
  let G (x) := (f x / (f x + g x)) • F x
  have hz (x) (hx : x ∉ K) : G x = 0 := by
    have hfx : f x = 0 := by
      rw [← Function.notMem_support,hsf]
      exact fun h => hx (interior_subset h)
    simp [G,hfx]
  refine ⟨K,G,hK,hs.trans interior_subset,contDiff_iff_contDiffAt.mpr ?_,?_,hz⟩
  · intro x
    by_cases hx : x ∈ K
    · have hφ : ContDiff ℝ 1 (fun y => f y / (f y + g y)) := hf'.div (hf'.add hg') hn
      exact hφ.contDiffAt.smul (hh hx)
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz y hy
  · intro x hx
    simp [G,(he x hx).2,div_self (he x hx).1]

/-- Every limit point admits a complete forward orbit within the
omega-limit, arriving at that point at any specified nonnegative time. -/
theorem compact_history (hD : IsCompact D) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
    (hγ : Solution D F γ) (q : E) (hq : q ∈ realTimeLimits γ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ v, IsIntegralCurveOn v (fun _ => F) (Ici 0) ∧ v s = q ∧
      MapsTo v (Ici 0) (realTimeLimits γ) := by
  obtain ⟨K,G,hK,hDK,hG,hEq,hz⟩ := compact_extension hD hf
  obtain ⟨Φ,hΦ⟩ := PlanarReturn.forward_of_cutoff hK hG hz
  have hu : Solution K G γ := by
    refine ⟨fun _ ht => hDK (hγ.mem ht),?_⟩
    intro t ht
    change HasDerivWithinAt γ (G (γ t)) (Ici 0) t
    rw [hEq (hγ.mem ht)]
    exact hγ.curve t ht
  have htrack : TracksAllWindows Φ γ := by
    intro T _ ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he := (hu.shift ht).unique (hΦ.sol _ (hu.mem ht)) hK (fun _ _ => hG.contDiffAt)
      (by simp [hΦ.zero _ (hu.mem ht)])
    intro a ha
    rw [add_comm,show γ (a+t) = Φ a (γ t) from he ha.1,dist_self]
    exact hε
  have hev : ∀ᶠ t in atTop, γ t ∈ D :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hγ.mem ht
  have hsub := realTimeLimits_subset hD.isClosed hev
  have hinv := htrack.realTimeLimits_image_eq hK (hev.mono fun _ h => hDK h)
    (fun _ => (hΦ.continuous hK (fun _ _ => hG.contDiffAt)).mono
      (prod_mono_left Icc_subset_Ici_self))
  obtain ⟨p,hp,he⟩ : q ∈ Φ s '' realTimeLimits γ := by rwa [hinv s hs]
  have hm : MapsTo (fun t => Φ t p) (Ici 0) (realTimeLimits γ) := by
    intro t ht
    rw [← hinv t ht]
    exact mem_image_of_mem _ hp
  refine ⟨_,?_,he,hm⟩
  intro t ht
  change HasDerivWithinAt (fun x => Φ x p) (F (Φ t p)) (Ici 0) t
  rw [← hEq (show Φ t p ∈ D from hsub (hm ht))]
  exact (hΦ.sol _ (hDK (hsub hp))).curve t ht

end CQL.PlanarLimit
