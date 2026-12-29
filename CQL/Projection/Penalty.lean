module

public import CQL.Projection.Slabs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Interior minima for a common perturbed residual

A positive small quadratic penalty strictly separates the sample
from the boundary, even when the zero set is unbounded. For this
fixed penalty every sufficiently small linear tilt still works.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Set
open scoped Topology ContDiff

variable {ι : Type*} [Fintype ι] {i : ι} {f : Space ι → ℝ} {x : Space ι}

def penalized (f : Space ι → ℝ) (t : ℝ) (z : Space ι) := f z ^ 2 + t * sq z
def tilt (g : Space ι → ℝ) (b : Space ι) (z : Space ι) := g z - ∑ j, b j * z j

omit [Fintype ι] in
private theorem preserve_gap {E : Type*} [TopologicalSpace E] {q : E → Space ι → ℝ}
    {B : Set (Space ι)} (hc : Continuous (Function.uncurry q)) (hb : IsCompact B)
    {p : E} (h : ∀ y ∈ B, q p x < q p y) :
    ∀ᶠ u in 𝓝 p, ∀ y ∈ B, q u x < q u y := by
  apply hb.eventually_forall_of_forall_eventually
  intro y hy
  have hh : Continuous (fun z : E × Space ι => q z.1 x) :=
    hc.comp (continuous_fst.prodMk continuous_const)
  exact hh.continuousAt.eventually_lt hc.continuousAt (h y hy)

theorem boundary_gap (hf : Continuous f) (hx : f x = 0)
    {B : Set (Space ι)} (hb : IsCompact B) (he : ∀ y ∈ B, f y = 0 → sq x < sq y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ B, penalized f t x < penalized f t y := by
  have hc : Continuous (Function.uncurry (penalized f)) :=
    ((hf.comp continuous_snd).pow 2).add
      (continuous_fst.mul (sq_smooth.continuous.comp continuous_snd))
  have hs : IsCompact (B ∩ {y | sq y ≤ sq x}) :=
    hb.inter_right (isClosed_le sq_smooth.continuous continuous_const)
  have hg (y) (hy : y ∈ B ∩ {y | sq y ≤ sq x}) :
      penalized f 0 x < penalized f 0 y := by
    have hn : f y ≠ 0 := fun h => (he y hy.1 h).not_ge hy.2
    simpa [penalized,hx] using (sq_pos_of_ne_zero hn)
  have hp := (preserve_gap hc hs hg).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [hp,self_mem_nhdsWithin] with t ht ht0 y hy
  rcases le_or_gt (sq y) (sq x) with h | h
  · exact ht y ⟨hy,h⟩
  have h' := mul_lt_mul_of_pos_left h (show 0 < t from ht0)
  rw [penalized,penalized,hx]
  linarith [sq_nonneg (f y)]

theorem tilted_minimum {K V : Set (Space ι)} {g : Space ι → ℝ}
    (hk : IsCompact K) (hv : IsOpen V) (hx : x ∈ V) (hs : V ⊆ K) (hg : Continuous g)
    (h : ∀ y ∈ K \ V, g x < g y) :
    ∀ᶠ b in 𝓝 (0 : Space ι), ∃ y ∈ V, IsLocalMin (tilt g b) y := by
  have ht : Continuous (Function.uncurry (tilt g)) := by
    apply (hg.comp continuous_snd).sub
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  have hh (y) (hy : y ∈ K \ V) : tilt g 0 x < tilt g 0 y := by
    simpa [tilt] using h y hy
  filter_upwards [preserve_gap ht (hk.diff hv) hh] with b hb
  have hc : Continuous (tilt g b) := ht.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn ⟨x,hs hx⟩ hc.continuousOn
  have hy' : y ∈ V := by
    by_contra hn
    exact (hb y ⟨hy,hn⟩).not_ge (hm (hs hx))
  exact ⟨y,hy',hm.isLocalMin (mem_of_superset (hv.mem_nhds hy') hs)⟩

theorem projected_minimum (hf : Continuous f) (hx : f x = 0)
    (h : NoInterval (shadow i f)) {U : Set ℝ} (hu : U ∈ 𝓝 (x i)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ b : Space ι in 𝓝 0,
      ∃ y, y i ∈ U ∧ IsLocalMin (tilt (penalized f t) b) y := by
  obtain ⟨K,V,hk,hv,hv',hs,hu',he⟩ := slab h hu
  filter_upwards [boundary_gap hf hx (hk.diff hv) he] with t ht
  have hc : Continuous (penalized f t) :=
    (hf.pow 2).add (continuous_const.mul sq_smooth.continuous)
  filter_upwards [tilted_minimum hk hv hv' hs hc ht] with b hb
  obtain ⟨y,hy,hmin⟩ := hb
  exact ⟨y,hu' y hy,hmin⟩

end CQL.Projection
