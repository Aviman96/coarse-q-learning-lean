module

public import CQL.Math.CompactPathLimits
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Projection of a path that tracks a flow

Intertwining is required only on the omega-limit set. Uniform continuity
controls the discrepancy off that set, for all sufficiently late starts
and all durations in a given compact window.
-/

@[expose] public section
noncomputable section
namespace CQL
open Set Filter Metric
open scoped Topology

theorem TracksAllWindows.project_limit {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} {Z : ℝ → X} {Φ : ℝ → X → X} {Ψ : ℝ → Y → Y}
    (h : TracksAllWindows Φ Z) (hk : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K)
    (hΦ : ∀ b : ℝ, ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Icc 0 b ×ˢ K))
    {f : X → Y} (hf : Continuous f)
    (hΨ : ∀ b : ℝ, ContinuousOn (fun p : ℝ × X => Ψ p.1 (f p.2)) (Icc 0 b ×ˢ K))
    (hl : ∀ z ∈ realTimeLimits Z, ∀ t ≥ (0:ℝ), f (Φ t z) = Ψ t (f z)) :
    TracksAllWindows Ψ (f ∘ Z) := by
  intro b hb ε hε
  have hc : IsCompact (Icc 0 b ×ˢ K) := isCompact_Icc.prod hk
  let G (p : ℝ × X) := Φ p.1 p.2
  have hg := hk.union (hc.image_of_continuousOn (hΦ b))
  have hu := hg.uniformContinuousOn_of_continuous hf.continuousOn
  have hd := hc.uniformContinuousOn_of_continuous
    (continuous_dist.comp_continuousOn ((hf.comp_continuousOn (hΦ b)).prodMk (hΨ b)))
  obtain ⟨δ,hδ,ha⟩ := uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  obtain ⟨r,hr,hd'⟩ := uniformContinuousOn_iff.mp hd (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop N, h b hb δ hδ, eventually_near_realTimeLimits hk he hr]
    with t ht ht' hz
  obtain ⟨z,hz,hclose⟩ := hz
  intro u hu
  have ha' := ha (Z (t+u)) (Or.inl (hN _ (ht.trans (le_add_of_nonneg_right hu.1))))
    (G (u,Z t)) (Or.inr (mem_image_of_mem G (show (u,Z t) ∈ Icc 0 b ×ˢ K from
      ⟨hu,hN t ht⟩))) (ht' u hu)
  have he' := hd' (u,Z t) ⟨hu,hN t ht⟩ (u,z) ⟨hu,realTimeLimits_subset hk.isClosed he hz⟩
    (by rw [Prod.dist_eq, dist_self]; exact max_lt hr hclose)
  change dist (dist (f (Φ u (Z t))) (Ψ u (f (Z t)))) (dist (f (Φ u z)) (Ψ u (f z))) < ε/2 at he'
  rw [hl z hz u hu.1,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at he'
  exact (dist_triangle _ (f (G (u,Z t))) _).trans_lt (by
    change dist (f (Z (t+u))) (f (G (u,Z t))) +
      dist (f (Φ u (Z t))) (Ψ u (f (Z t))) < ε
    linarith)

end CQL
