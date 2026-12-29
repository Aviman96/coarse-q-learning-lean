module

public import CQL.Dynamics.JointStoppedEuler
import Mathlib.Tactic.Linarith

/-!
# A compact attracting neighborhood for physical harmonic learning

A target is a compact invariant set in joint coordinates. The tube
and attraction estimates are measured in the sufficient statistics
where the noise is additive. Forward times are physical learning times.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}
variable {K V : Set (Valuation S × Valuation S)} {p : Valuation S × Valuation S}

structure Basin (T : ReducedTree S) (β : Sensitivity) (K V : Set (Valuation S × Valuation S)) : Prop where
  target : IsCompact K
  compact : IsCompact V
  domain : V ⊆ jointStateDomain S
  inside : K ⊆ V
  flow : ∀ t ≥ (0:ℝ), MapsTo (jointFlow T β t) K K
  tube : ∃ ε > (0:ℝ), ∀ z ∈ jointStateDomain S, ∀ q ∈ K,
    dist (jointToSufficient z) (jointToSufficient q) < ε → z ∈ V
  attraction : ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ z ∈ V, ∃ q ∈ K,
    dist (jointToSufficient (jointFlow T β t z)) (jointToSufficient q) < ε

theorem uniform_window {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : ℝ × X → Y} {A : Set X} {b : ℝ} (hu : UniformContinuousOn f (Icc 0 b ×ˢ A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ z ∈ A, ∀ x ∈ A, dist z x < r →
      ∀ t ∈ Icc (0:ℝ) b, dist (f (t,z)) (f (t,x)) < ε := by
  obtain ⟨c,hc,hw⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨c,hc,?_⟩
  intro z hz x hx hzx t ht
  apply hw (t,z) ⟨ht,hz⟩ (t,x) ⟨ht,hx⟩
  rw [Prod.dist_eq,dist_self]
  exact max_lt hc hzx

theorem Basin.long (h : Basin T β K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ t ≥ b, ∀ z ∈ V, ∃ q ∈ K,
      dist (jointToSufficient (jointFlow T β t z)) (jointToSufficient q) < ε := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.attraction ε hε)
  exact ⟨max 1 b,lt_of_lt_of_le one_pos (le_max_left _ _),
    fun t ht => hb t ((le_max_right _ _).trans ht)⟩

theorem Basin.short (h : Basin T β K V) (hp : p ∈ K) {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    ∃ r > (0:ℝ), ∀ z ∈ jointStateDomain S, dist z p < r →
      z ∈ V ∧ ∀ t ∈ Icc (0:ℝ) b, ∃ q ∈ K,
        dist (jointToSufficient (jointFlow T β t z)) (jointToSufficient q) < ε := by
  obtain ⟨d,hd,ht⟩ := h.tube
  have hc : Continuous (@jointToSufficient S) := contDiff_jointToSufficient.continuous
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := p)) d hd
  let f (z : ℝ × (Valuation S × Valuation S)) := jointToSufficient (jointFlow T β z.1 z.2)
  have hc' : ContinuousOn f (Icc 0 b ×ˢ V) :=
    hc.comp_continuousOn (jointFlow_continuousOn_compact T β b h.compact h.domain)
  have hu : UniformContinuousOn f (Icc 0 b ×ˢ V) :=
    (isCompact_Icc.prod h.compact).uniformContinuousOn_of_continuous hc'
  obtain ⟨c,hc₀,hw⟩ := uniform_window hu hε
  refine ⟨min a c,lt_min ha hc₀,?_⟩
  intro z hz hzp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hzp
  have hv := ht z hz _ hp (ha' h₁)
  refine ⟨hv,?_⟩
  intro t htb
  exact ⟨jointFlow T β t p,h.flow t htb.1 hp,hw z hv p (h.inside hp) h₂ t htb⟩

end CQL.Capture
