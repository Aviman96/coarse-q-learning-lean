module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! Compact tests on a continuously moving graph. -/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Filter
open scoped Topology

variable {X Y ι : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
variable {l : Filter ι} {K : Set X}

/-- A test near each point of a compact set holds uniformly in the
auxiliary parameter. No continuity away from that set is required. -/
theorem compact_test (hK : IsCompact K) {P : X → ι → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in (𝓝 x) ×ˢ l, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P x i := by
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_prod_iff.mp
    (hK.mem_nhdsSet_prod_of_forall (s := {p : X × ι | P p.1 p.2}) h)
  filter_upwards [hV] with i hi x hx
  exact hsub (show (x,i) ∈ U ×ˢ V from ⟨mem_of_mem_nhds ((nhds_le_nhdsSet hx) hU),hi⟩)

/-- Uniform approximation places the whole graph in any prescribed
neighborhood of the limiting graph over a compact domain. -/
theorem graph_test (hK : IsCompact K) {g : X → Y} {f : ι → X → Y}
    (hg : Continuous g) (hf : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ K, dist (f i x) (g x) < ε)
    {P : X → ι → Y → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ p in 𝓝 x ×ˢ (l ×ˢ 𝓝 (g x)), P p.1 p.2.1 p.2.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P x i (f i x) := by
  have hh : ∀ᶠ p in l ×ˢ 𝓝 (0:ℝ), ∀ x ∈ K, ∀ y, dist y (g x) < p.2 → P x p.1 y := by
    apply compact_test hK
    intro x hx
    obtain ⟨U,hU,V,hV,huv⟩ := mem_prod_iff.mp (hp x hx)
    obtain ⟨A,hA,B,hB,hab⟩ := mem_prod_iff.mp hV
    obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hB
    have hm : g ⁻¹' Metric.ball (g x) (ε/2) ∈ 𝓝 x :=
      hg.continuousAt (Metric.ball_mem_nhds (g x) (half_pos he))
    refine mem_prod_iff.mpr ⟨_,inter_mem hU hm,_,prod_mem_prod hA
      (gt_mem_nhds (half_pos he)),?_⟩
    rintro ⟨z,i,r⟩ ⟨⟨hz,hz'⟩,hi,hr⟩ y hy
    refine huv (show (z,i,y) ∈ U ×ˢ V from ⟨hz,hab ⟨hi,hb ?_⟩⟩)
    apply Metric.mem_ball.mpr
    apply (dist_triangle y (g z) (g x)).trans_lt
    change dist (g z) (g x) < ε/2 at hz'
    change r < ε/2 at hr
    change dist y (g z) < r at hy
    linarith
  obtain ⟨A,ha,B,hb,hab⟩ := mem_prod_iff.mp hh
  obtain ⟨u,hu,hu'⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
    (t := Ioi (0:ℝ)) hb) self_mem_nhdsWithin)
  filter_upwards [ha,hf u hu'] with i hi hi' x hx
  exact hab (show (i,u) ∈ A ×ˢ B from ⟨hi,hu⟩) x hx (f i x) (hi' x hx)

end CQL.PlanarReturn
