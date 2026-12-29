module

public import CQL.Math.CompactPathLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! ## Full positive-time invariance for limits of a tracked path

In Proposition A.5, a preimage in the limit set is obtained by taking a limit
of earlier path values. The ambient semiflow need only exist forward in time.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CQL
variable {E : Type*} [MetricSpace E] {Φ : ℝ → E → E} {Z : ℝ → E} {K : Set E}

/-- Shift a convergent sequence of path values through the finite-window estimate. -/
theorem TracksAllWindows.tendsto_shift (h : TracksAllWindows Φ Z)
    (he : ∀ᶠ t in atTop, Z t ∈ K)
    (hΦ : ∀ b : ℝ, ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 b ×ˢ K))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {p : E} (hp : p ∈ K)
    (hz : Tendsto (fun n => Z (t n)) atTop (𝓝 p)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => Z (t n+s)) atTop (𝓝 (Φ s p)) := by
  have htime : s ∈ Icc (0:ℝ) (s+1) := ⟨hs,by linarith⟩
  have hinput : Tendsto (fun n => (s,Z (t n))) atTop (𝓝[Icc 0 (s+1) ×ˢ K] (s,p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hz,
      (ht.eventually he).mono fun _ hk => ⟨htime,hk⟩⟩
  have hstart := (hΦ (s+1) (s,p) ⟨htime,hp⟩).tendsto.comp hinput
  apply hstart.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (h (s+1) (by linarith) ε hε)] with n hn
  simpa only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    using hn s htime

/-- Every fixed nonnegative-time map sends the limit set onto itself, even if it
does not admit global backward trajectories on the ambient state space. -/
theorem TracksAllWindows.realTimeLimits_image_eq (h : TracksAllWindows Φ Z)
    (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K)
    (hΦ : ∀ b : ℝ, ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 b ×ˢ K))
    (s : ℝ) (hs : 0 ≤ s) : Φ s '' realTimeLimits Z = realTimeLimits Z := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨t,ht,hz⟩ := hp
    refine ⟨fun n => t n+s, tendsto_atTop_add_const_right _ _ ht, ?_⟩
    exact h.tendsto_shift he hΦ ht (hK.isClosed.mem_of_tendsto hz (ht.eventually he)) hz hs
  · rintro p ⟨t,ht,hz⟩
    let v (n : ℕ) := t n-s
    have hv : Tendsto v atTop atTop := by
      simpa [v,sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) ht
    obtain ⟨q,hq,j,hj,hlim⟩ := hK.tendsto_subseq' (hv.eventually he).frequently
    have hjv : Tendsto (fun n => v (j n)) atTop atTop := hv.comp hj.tendsto_atTop
    refine ⟨q,⟨fun n => v (j n),hjv,hlim⟩,?_⟩
    have hnext := h.tendsto_shift he hΦ hjv hq hlim hs
    have hsame : Tendsto (fun n => Z (v (j n)+s)) atTop (𝓝 p) := by
      simpa [v,Function.comp_def] using hz.comp hj.tendsto_atTop
    exact tendsto_nhds_unique hnext hsame

end CQL
