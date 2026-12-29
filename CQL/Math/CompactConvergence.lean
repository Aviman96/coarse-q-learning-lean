module

public import CQL.Math.CompactSemiflow
public import CQL.Math.ChainComponents
public import CQL.Math.APTInternalChains
import Mathlib.Topology.Separation.Connected

/-!
# Recurrent points and convergence in a compact forward region

December C.2. An actual trajectory tracks its own semiflow exactly.
Its nonempty connected omega limit consists of recurrent points. A
finite recurrent set thus implies convergence for every solution.
-/

@[expose] public section
noncomputable section
namespace CQL.Persistence
open Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set E} {F : E → E} {Φ : ℝ → E → E} {u : ℝ → E}

def recurrent (D : Set E) (Φ : ℝ → E → E) := {x | ChainRecurrentIn Φ D x}

theorem constant_solution {x : E} (hx : x ∈ D) (hz : F x = 0) :
    Solution D F (fun _ => x) :=
  ⟨fun _ _ => hx,fun t _ => by simpa only [hz] using
    ((hasDerivAt_const t x).hasDerivWithinAt (s := Ici 0))⟩

theorem Forward.zero_recurrent (h : Forward D F Φ) (hD : IsCompact D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) {x : E} (hx : x ∈ D) (hz : F x = 0) :
    x ∈ recurrent D Φ := by
  have he := (h.sol x hx).unique (constant_solution hx hz) hD hf (h.zero x hx)
  refine ⟨hx,fun ε he' T ht => InternalChain.iff_transGen.mpr (.single ?_)⟩
  exact ⟨hx,hx,T,le_rfl,fun _ ha => h.maps _ ha.1 hx,by simpa only [he ht.le,dist_self] using he'⟩

omit [NormedSpace ℝ E] in
theorem lift_recurrence {L : Set E} (hl : L ⊆ D) (hc : InternallyChainTransitive Φ L) :
    L ⊆ recurrent D Φ := by
  intro x hx
  refine ⟨hl hx,?_⟩
  intro ε he T ht
  obtain ⟨n,hn,z,d,hz,hend,hin,hs⟩ := hc x hx x hx ε he T ht
  exact ⟨n,hn,z,d,hz,hend,fun i hi => hl (hin i hi),
    fun i hi => ⟨(hs i hi).1,fun t ha => hl ((hs i hi).2.1 t ha),(hs i hi).2.2⟩⟩

theorem Forward.converges (h : Forward D F Φ) (hD : IsCompact D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) (hfin : (recurrent D Φ).Finite)
    (hu : Solution D F u) : ∃ p ∈ recurrent D Φ, Tendsto u atTop (𝓝 p) := by
  have hm : ∀ᶠ t in atTop, u t ∈ D :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hu.mem ht
  have track : TracksAllWindows Φ u := by
    intro T _ ε he
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    intro s hs
    have hx := hu.mem ht
    have heq : u (s+t) = Φ s (u t) :=
      (hu.shift ht).unique (h.sol _ hx) hD hf (by simp [h.zero _ hx]) hs.1
    rwa [add_comm,heq,dist_self]
  obtain ⟨⟨p,hp⟩,_,hc,hs,_,hi⟩ := track.compact_limit_properties hD hm
    hu.curve.continuousOn (fun _ => (h.continuous hD hf).mono
      (prod_mono Icc_subset_Ici_self (Subset.refl _)))
  have hr := lift_recurrence hs hi
  have he : (realTimeLimits u).Subsingleton := by
    by_contra hn
    exact hc.isPreconnected.infinite_of_nontrivial (not_subsingleton_iff.mp hn) (hfin.subset hr)
  have heq : realTimeLimits u = {p} := he.eq_singleton_of_mem hp
  refine ⟨p,hr hp,?_⟩
  have hl := tendsto_nhdsSet_realTimeLimits hD hm
  rwa [heq,nhdsSet_singleton] at hl

end CQL.Persistence
