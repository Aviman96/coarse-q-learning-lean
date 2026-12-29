module

public import CQL.Math.FlowWindows
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Compact positively invariant sets and their forward semiflows

December C.2. A forward solution inside the compact set is supplied
from each initial point. Smoothness implies uniqueness and continuity
on this set, without requiring that trajectories have preimages in it.
-/

@[expose] public section
noncomputable section
namespace CQL.Persistence
open Filter Set
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Solution (D : Set E) (F : E → E) (u : ℝ → E) : Prop where
  mem : MapsTo u (Ici 0) D
  curve : IsIntegralCurveOn u (fun _ => F) (Ici 0)

structure Forward (D : Set E) (F : E → E) (Φ : ℝ → E → E) : Prop where
  zero : ∀ x ∈ D, Φ 0 x = x
  sol : ∀ x ∈ D, Solution D F (fun t => Φ t x)

variable {D : Set E} {F : E → E} {Φ : ℝ → E → E} {u v : ℝ → E}

theorem Solution.shift (h : Solution D F u) {s : ℝ} (hs : 0 ≤ s) :
    Solution D F (fun t => u (t+s)) := by
  refine ⟨fun _ ht => h.mem (add_nonneg ht hs),?_⟩
  intro r hr
  have hd : HasDerivWithinAt (fun x : ℝ => x+s) 1 (Ici 0) r :=
    ((hasDerivAt_id' r).add_const s).hasDerivWithinAt
  simpa only [Function.comp_def,one_smul] using
    (h.curve (r+s) (add_nonneg hr hs)).scomp r hd (fun _ hx => add_nonneg hx hs)

theorem lipschitz (hD : IsCompact D) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) :
    ∃ L : ℝ≥0, LipschitzOnWith L F D := by
  have hl : LocallyLipschitzOn D F := by
    intro x hx
    obtain ⟨L,V,hV,hL⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  exact hl.exists_lipschitzOnWith_of_compact hD

theorem Solution.bound {L : ℝ≥0} (hu : Solution D F u) (hv : Solution D F v)
    (hL : LipschitzOnWith L F D) {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) (v t) ≤ dist (u 0) (v 0) * Real.exp (L*t) := by
  have hu' := hu.curve.mono (Icc_subset_Ici_self : Icc (0:ℝ) t ⊆ Ici 0)
  have hv' := hv.curve.mono (Icc_subset_Ici_self : Icc (0:ℝ) t ⊆ Ici 0)
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => D)
    (fun _ _ => hL) hu'.continuousOn
    (fun a ha => (hu' a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun _ ha => hu.mem ha.1) hv'.continuousOn
    (fun a ha => (hv' a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun _ ha => hv.mem ha.1) (δ := dist (u 0) (v 0)) le_rfl t ⟨ht,le_rfl⟩
  simpa only [sub_zero] using h

theorem Solution.unique (hu : Solution D F u) (hv : Solution D F v)
    (hD : IsCompact D) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
    (he : u 0 = v 0) : EqOn u v (Ici 0) := by
  obtain ⟨_,hL⟩ := lipschitz hD hf
  intro t ht
  simpa [he] using hu.bound hv hL ht

theorem Forward.maps (h : Forward D F Φ) (t : ℝ) (ht : 0 ≤ t) : MapsTo (Φ t) D D :=
  fun _ hx => (h.sol _ hx).mem ht

theorem Forward.add (h : Forward D F Φ) (hD : IsCompact D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) :
    ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Φ (t+s) x = Φ t (Φ s x) := by
  intro x hx t ht s hs
  have hq := h.maps s hs hx
  exact ((h.sol x hx).shift hs).unique (h.sol _ hq) hD hf (by simp [h.zero _ hq]) ht

theorem Forward.continuous (h : Forward D F Φ) (hD : IsCompact D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) :
    ContinuousOn (fun a : ℝ × E => Φ a.1 a.2) (Ici 0 ×ˢ D) := by
  obtain ⟨L,hL⟩ := lipschitz hD hf
  rintro ⟨t,p⟩ ⟨ht,hp⟩
  let g := fun z : ℝ × E => dist z.2 p * Real.exp (L*z.1) + dist (Φ z.1 p) (Φ t p)
  have hc : ContinuousWithinAt (fun z : ℝ × E => Φ z.1 p) (Ici 0 ×ˢ D) (t,p) :=
    ((h.sol p hp).curve.continuousOn t ht).comp
      (f := Prod.fst) (s := Ici 0 ×ˢ D) (x := (t,p)) continuousWithinAt_fst
      (fun _ hz => hz.1)
  have hg : ContinuousWithinAt g (Ici 0 ×ˢ D) (t,p) := by
    apply ContinuousWithinAt.add _ (hc.dist continuousWithinAt_const)
    fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto g _ (𝓝 0) by simpa only [g, dist_self, zero_mul, add_zero] using hg.tendsto)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hb := (h.sol z.2 hz.2).bound (h.sol p hp) hL hz.1
  simp only [h.zero _ hz.2,h.zero _ hp] at hb
  exact (dist_triangle _ (Φ z.1 p) _).trans (add_le_add_left hb _)

end CQL.Persistence
