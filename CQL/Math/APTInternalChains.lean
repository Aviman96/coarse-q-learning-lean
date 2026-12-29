module

public import CQL.Math.APTInvariance
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Internal chain transitivity of a compactly contained asymptotic pseudo-trajectory

Proposition A.5, Appendix lines 328–330 and 379–382. Follow a late segment
from a visit near the first point to a later visit near the second. A uniform
partition and a small displacement of each node into the limit set produce
the finite internal chain with its prescribed endpoints.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CQL
variable {E : Type*} [MetricSpace E] {Φ : ℝ → E → E} {Z : ℝ → E} {K : Set E}

private theorem window_partition {T u : ℝ} (hT : 0 < T) (hu : T ≤ u) :
    ∃ n : ℕ, 0 < n ∧ ∃ d ∈ Icc T (2*T), (n:ℝ)*d = u := by
  let n := ⌊u/T⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((one_le_div hT).mpr hu)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have lower : (n:ℝ)*T ≤ u := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (hT.le.trans hu) hT.le))
  have upper : u < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (u/T))
  have hone : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n,hn,u/n,⟨(le_div_iff₀ hnR).mpr (by linarith), (div_le_iff₀ hnR).mpr ?_⟩,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hone) hT.le]
  · field_simp

private theorem visit_after {p : E} (hp : p ∈ realTimeLimits Z) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t ≥ a, dist (Z t) p < r := by
  obtain ⟨v,hv,hp⟩ := hp
  obtain ⟨n,hn⟩ := ((hv.eventually_ge_atTop a).and (Metric.tendsto_nhds.mp hp r hr)).exists
  exact ⟨v n,hn⟩

theorem TracksAllWindows.internallyChainTransitive (h : TracksAllWindows Φ Z)
    (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K)
    (hΦ : ∀ b : ℝ, ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 b ×ˢ K)) :
    InternallyChainTransitive Φ (realTimeLimits Z) := by
  intro p hp q hq ε hε T hT
  let L := realTimeLimits Z
  have hsub : L ⊆ K := realTimeLimits_subset hK.isClosed he
  have hh : 0 < ε/3 := by linarith
  have hU := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hΦ (2*T))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hU (ε/3) hh
  let r := min δ (ε/3)
  have hr : 0 < r := lt_min hδ hh
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp
    ((he.and (eventually_near_realTimeLimits hK he hr)).and (h (2*T) (by linarith) (ε/3) hh))
  obtain ⟨a,ha,hp'⟩ := visit_after hp a₀ hr
  obtain ⟨b,hb,hq'⟩ := visit_after hq (a+T) hr
  obtain ⟨n,hn,d,hd,hlen⟩ := window_partition hT (u := b-a) (by linarith)
  let time (i : ℕ) := a + (i:ℝ)*d
  have hfirst : time 0 = a := by simp [time]
  have hlast : time n = b := by dsimp [time]; linarith
  have hstep (i : ℕ) : time (i+1) = time i+d := by push_cast [time]; ring
  have hlate (i : ℕ) : a₀ ≤ time i := ha.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hd.1)))
  choose w hw hwclose using fun i => (ha₀ (time i) (hlate i)).1.2
  let z (i : ℕ) := if i=0 then p else if i=n then q else w i
  have node (i : ℕ) : z i ∈ L ∧ dist (Z (time i)) (z i) < r := by
    by_cases hi : i=0
    · subst i
      simpa [z,hfirst] using And.intro hp hp'
    · by_cases hin : i=n
      · subst i
        simpa [z,hi,hlast] using And.intro hq hq'
      · simpa [z,hi,hin] using And.intro (hw i) (hwclose i)
  refine ⟨n,hn,z,fun _ => d,by simp [z],by simp [z,hn.ne'],fun i _ => (node i).1,?_⟩
  intro i _
  have hd' : d ∈ Icc 0 (2*T) := ⟨hT.le.trans hd.1,hd.2⟩
  refine ⟨hd.1,?_,?_⟩
  · intro t ht
    rw [← h.realTimeLimits_image_eq hK he hΦ t ht.1]
    exact mem_image_of_mem _ (node i).1
  · have hpair : dist ((d,z i) : ℝ × E) (d,Z (time i)) < δ := by
      simpa [Prod.dist_eq,dist_comm] using (node i).2.trans_le (min_le_left δ (ε/3))
    have hbase := ha₀ (time i) (hlate i)
    have hflow := hu (d,z i) ⟨hd',hsub (node i).1⟩ (d,Z (time i)) ⟨hd',hbase.1.1⟩ hpair
    change dist (Φ d (z i)) (Φ d (Z (time i))) < ε/3 at hflow
    have htrack := hbase.2 d hd'
    rw [← hstep i, dist_comm] at htrack
    have hnode := (node (i+1)).2.trans_le (min_le_right δ (ε/3))
    linarith [dist_triangle (Φ d (z i)) (Φ d (Z (time i))) (Z (time (i+1))),
      dist_triangle (Φ d (z i)) (Z (time (i+1))) (z (i+1))]

/-- The complete deterministic compact-limit result that applies on each good
sample path of the actual stochastic approximation. -/
theorem TracksAllWindows.compact_limit_properties (h : TracksAllWindows Φ Z)
    (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K) (hZ : ContinuousOn Z (Ici 0))
    (hΦ : ∀ b : ℝ, ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 b ×ˢ K)) :
    (realTimeLimits Z).Nonempty ∧ IsCompact (realTimeLimits Z) ∧ IsConnected (realTimeLimits Z) ∧
      realTimeLimits Z ⊆ K ∧ (∀ t ≥ 0, Φ t '' realTimeLimits Z = realTimeLimits Z) ∧
      InternallyChainTransitive Φ (realTimeLimits Z) :=
  ⟨realTimeLimits_nonempty hK he, isCompact_realTimeLimits hK he, isConnected_realTimeLimits hK he hZ,
    realTimeLimits_subset hK.isClosed he, h.realTimeLimits_image_eq hK he hΦ,
    h.internallyChainTransitive hK he hΦ⟩

end CQL
