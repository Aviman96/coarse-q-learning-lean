module

public import CQL.PeriodRegion.RegularLimit
public import CQL.Math.ChainSubdivision
import Mathlib.Tactic.Linarith

/-!
# Compact saturated regions

We construct complete trajectories on the given compact set, with no
extension of the field outside its open domain. If one point belongs to
every forward limit set, we can form internal chains with just two hops.
To reach a prescribed target take a cluster point of its long prehistories
and apply the same forward approximation at that cluster point.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

/-- Time first, for use with the project's internal chain predicate. -/
def evolve (D : Set Plane) (F : Plane → Plane) (t : ℝ) (x : Plane) := flow D F (x,t)

variable {D K : Set Plane} {F : Plane → Plane} {x y : Plane}
  (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
  (hk : IsCompact K) (hs : K ⊆ D) (ha : Saturated D F K)
include hD hF hk hs ha

theorem complete (hx : x ∈ K) (t : ℝ) : (x,t) ∈ domain D F := by
  rcases le_total 0 t with ht | ht
  · exact ha.forward hD hF hk hs hx ht
  have he : K ×ˢ ({0} : Set ℝ) ⊆ domain D F := by
    rintro ⟨z,s⟩ ⟨hz,hs'⟩
    change s = 0 at hs'
    subst s
    exact (Reaches.zero F (hs hz)).mem_domain
  obtain ⟨U,V,_,hv,hU,hV,h⟩ := generalized_tube_lemma hk isCompact_singleton
    (isOpen_domain hD hF) he
  obtain ⟨δ,hd,hδ⟩ := ((hv.eventually_mem (hV (mem_singleton 0))).filter_mono
    (nhdsWithin_le_nhds (s := Iio 0)) |>.and self_mem_nhdsWithin).exists
  have short (z : Plane) (hz : z ∈ K) : (z,δ) ∈ domain D F := h ⟨hU hz,hd⟩
  have steps (n : ℕ) : (x,(n:ℝ)*δ) ∈ domain D F := by
    induction n with
    | zero => simpa using (Reaches.zero F (hs hx)).mem_domain
    | succ n ih =>
      have hr := reaches_flow ih
      have hh := hr.add hF (reaches_flow (short _ (ha hr hx)))
      simpa only [Nat.cast_succ,add_mul,one_mul] using hh.mem_domain
  obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
  exact domain_mono_time (steps n) (mem_uIcc_of_ge ((div_lt_iff_of_neg hδ).mp hn).le ht)

theorem reaches (hx : x ∈ K) (t : ℝ) : Reaches D F x t (evolve D F t x) :=
  reaches_flow (complete hD hF hk hs ha hx t)

theorem equality_invariance (t : ℝ) : evolve D F t '' K = K := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ha (reaches hD hF hk hs ha hx t) hx
  intro y hy
  have hr := reaches hD hF hk hs ha hy (-t)
  refine ⟨_,ha hr hy,?_⟩
  have hh := backwards hr
  rw [neg_neg] at hh
  exact hh.flow_eq hF

theorem continuous_flow :
    ContinuousOn (fun p : ℝ × Plane => evolve D F p.1 p.2) (Ici 0 ×ˢ K) := by
  intro p hp
  have hc : ContinuousAt (fun z : ℝ × Plane => (z.2,z.1)) p :=
    continuousAt_snd.prodMk continuousAt_fst
  exact ((analyticOnNhd_flow hD hF _ (complete hD hF hk hs ha hp.2 p.1)).continuousAt.comp
    (f := fun z : ℝ × Plane => (z.2,z.1))
    hc).continuousWithinAt

/-- A common omega-limit point on a compact saturated set suffices for
internal chains, even without any regularity of that point. -/
theorem chains_of_common_limit {z : Plane}
    (hl : ∀ x ∈ K, z ∈ realTimeLimits (fun t => evolve D F t x)) :
    InternallyChainTransitive (evolve D F) K := by
  let Φ := evolve D F
  have stay (a : Plane) (ha' : a ∈ K) (s : ℝ) : Φ s a ∈ K :=
    ha (reaches hD hF hk hs ha ha' s) ha'
  intro u hu v hv ε he T _
  have hit (a : Plane) (ha' : a ∈ K) : ∃ t ≥ T, dist (Φ t a) z < ε/2 := by
    obtain ⟨f,hf,hm⟩ := hl a ha'
    obtain ⟨n,ht,hn⟩ := ((hf.eventually (eventually_ge_atTop T)).and
      (Metric.tendsto_nhds.mp hm (ε/2) (half_pos he))).exists
    exact ⟨f n,ht,hn⟩
  let w (n : ℕ) := Φ (-(n:ℝ)) v
  obtain ⟨a,hak,j,hj,hlj⟩ := hk.tendsto_subseq (x := w) (fun n => stay v hv _)
  obtain ⟨s,_,hs'⟩ := hit a hak
  have hnear := near_end hD hF (reaches hD hF hk hs ha hak s)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hs'))
  have hj' : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop
  obtain ⟨n,hn,b,hb,hr⟩ := ((hj'.eventually (eventually_ge_atTop (T+s))).and
    (hlj.eventually hnear)).exists
  have hbk : b ∈ K := ha hr (stay v hv _)
  have heq : Φ ((j n:ℝ)-s) b = v := by
    have hh := backwards ((reaches hD hF hk hs ha hv (-(j n:ℝ))).add hF hr)
    rw [show -(-(j n:ℝ)+s) = (j n:ℝ)-s by ring] at hh
    exact hh.flow_eq hF
  obtain ⟨t,ht,htu⟩ := hit u hu
  have hjump : dist (Φ t u) b < ε := by
    have hb' : dist b z < ε/2 := Metric.mem_ball.mp hb
    linarith only [htu,hb',dist_triangle_right (Φ t u) b z]
  change InternalChain Φ K ε (Ici T) u v
  exact InternalChain.iff_transGen.mpr (.tail (.single
    ⟨hu,hbk,t,ht,fun r _ => stay u hu r,hjump⟩)
    ⟨hbk,hv,(j n:ℝ)-s,le_sub_iff_add_le.mpr hn,fun r _ => stay b hbk r,
      by rw [heq,dist_self]; exact he⟩)

end CQL.NestedDisks
