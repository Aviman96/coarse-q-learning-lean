module

public import CQL.Math.ChainSubdivision
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Upper semicontinuity of recurrent points

December 24, Lemma C.2, lines 3664–3674, pp. 72–73. Uniform approximation
of flows at the same states controls the perturbed segments. Uniform
continuity on the compact window also permits moving their endpoints.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace CQL

variable {E : Type*} [MetricSpace E] {ι : Type*} {l : Filter ι}
    {Φ : ι → ℝ → E → E} {Ψ : ℝ → E → E} {D : Set E}

/-- A common radius controls the change of flow and initial point together.
Only the moving sets need the same-state approximation. -/
theorem eventually_nearby_window {K : ι → Set E}
    (hD : IsCompact D) (hsub : ∀ i, K i ⊆ D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K i, dist (Φ i t x) (Ψ t x) < ε)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ r > (0:ℝ), r ≤ ε/4 ∧ ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K i, ∀ y ∈ D, dist x y < r → dist (Φ i t x) (Ψ t y) < ε/2 := by
  have h4 : 0 < ε/4 := by linarith
  have hc : IsCompact (Icc (0:ℝ) T ×ˢ D) := isCompact_Icc.prod hD
  have hU := hc.uniformContinuousOn_of_continuous
    (hΨ.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hU (ε/4) h4
  refine ⟨min δ (ε/4), lt_min hδ h4, min_le_right _ _, ?_⟩
  filter_upwards [hclose T hT (ε/4) h4] with i hi
  intro t ht x hx y hy hxy
  have hd : dist (t,x) (t,y) < δ := by
    simpa [Prod.dist_eq] using hxy.trans_le (min_le_left δ (ε/4))
  have hs : dist (Ψ t x) (Ψ t y) < ε/4 := hu (t,x) ⟨ht, hsub i hx⟩ (t,y) ⟨ht, hy⟩ hd
  linarith only [hs, hi t ht x hx, dist_triangle (Φ i t x) (Ψ t x) (Ψ t y)]

private theorem eventually_return_chain
    (hD : IsCompact D)
    (hadd : ∀ i, ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Φ i (t+s) x = Φ i t (Φ i s x))
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ D, dist (Φ i t x) (Ψ t x) < ε)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ᶠ i in l, ∀ p : E, ChainRecurrentIn (Φ i) D p →
      ∀ q ∈ D, dist p q < r → InternalChain Ψ D ε (Ici T) q q := by
  obtain ⟨r, hr, hsmall, hflow⟩ := eventually_nearby_window (K := fun _ => D)
    hD (fun _ => Subset.rfl) hΨ hclose (T := 2*T) (by linarith) hε
  refine ⟨r, hr, ?_⟩
  filter_upwards [hflow] with i hi
  intro p hp q hq hpq
  have hc := (hp.2 r hr T hT).subdivide (hadd i) hr hT
  exact hc.transfer hsmall hmap (fun x hx => ⟨x, hx, by rwa [dist_self]⟩)
    (fun t ht => hi t ⟨hT.le.trans ht.1, ht.2⟩) hq hq hpq hpq

/-- Limits of recurrent points of the perturbations are benchmark recurrent. -/
theorem chainRecurrentIn_of_tendsto [l.NeBot]
    (hD : IsCompact D)
    (hadd : ∀ i, ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Φ i (t+s) x = Φ i t (Φ i s x))
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ D, dist (Φ i t x) (Ψ t x) < ε)
    {z : ι → E} {p : E} (hz : ∀ᶠ i in l, ChainRecurrentIn (Φ i) D (z i))
    (hp : Tendsto z l (𝓝 p)) :
    ChainRecurrentIn Ψ D p := by
  have hm := hD.isClosed.mem_of_tendsto hp (hz.mono fun _ hi => hi.1)
  refine ⟨hm, ?_⟩
  intro ε hε T hT
  obtain ⟨r, hr, hchain⟩ := eventually_return_chain hD hadd hΨ hmap hclose hT hε
  obtain ⟨i, hi, hzi, hdist⟩ := (hchain.and (hz.and (Metric.tendsto_nhds.mp hp r hr))).exists
  exact hi _ hzi _ hm hdist

/-- Every open neighborhood of the benchmark recurrent set eventually contains
the entire recurrent set of each perturbation. Compactness makes the local
exclusions simultaneous on the complement of that neighborhood. -/
theorem eventually_chainRecurrentIn_subset
    (hD : IsCompact D)
    (hadd : ∀ i, ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Φ i (t+s) x = Φ i t (Φ i s x))
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ D, dist (Φ i t x) (Ψ t x) < ε)
    {U : Set E} (hU : IsOpen U) (hsub : {p | ChainRecurrentIn Ψ D p} ⊆ U) :
    ∀ᶠ i in l, {p | ChainRecurrentIn (Φ i) D p} ⊆ U := by
  have avoid : ∀ᶠ i in l, ∀ p ∈ D \ U, ¬ChainRecurrentIn (Φ i) D p := by
    refine (hD.diff hU).induction_on
      (p := fun S => ∀ᶠ i in l, ∀ p ∈ S, ¬ChainRecurrentIn (Φ i) D p)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ _ hp => hp.elim
    · exact fun _ _ hst ht => ht.mono fun _ hi x hx => hi x (hst hx)
    · intro s t hs ht
      filter_upwards [hs, ht] with i hi hj
      exact fun x hx => hx.elim (hi x) (hj x)
    · intro x hx
      by_contra hno
      apply hx.2
      apply hsub
      refine ⟨hx.1, ?_⟩
      intro ε hε T hT
      obtain ⟨r, hr, hchain⟩ := eventually_return_chain hD hadd hΨ hmap hclose hT hε
      by_contra hnr
      refine hno ⟨Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr), ?_⟩
      filter_upwards [hchain] with i hi
      exact fun p hp hrec => hnr (hi p hrec x hx.1 hp)
  filter_upwards [avoid] with i hi p hp
  exact by_contra fun h => hi p ⟨hp.1, h⟩ hp

end CQL
