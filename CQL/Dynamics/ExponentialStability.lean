module

public import CQL.Dynamics.Stability

/-!
# Consequences of a uniform exponential estimate

Appendix A.7–A.8, physical PDF pp. 51–52. Local exponential stability implies
both Lyapunov stability and local attraction on the same phase space. These
implications hold for general forward trajectory predicates.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace CQL

variable {E : Type*} [PseudoMetricSpace E] {D : Set E} {sol : (ℝ → E) → Set ℝ → Prop} {p : E}

theorem LocallyExponentiallyStable.lyapunovStable (h : LocallyExponentiallyStable D sol p) :
    LyapunovStable D sol p := by
  obtain ⟨δ, hδ, C, hC, α, hα, hh⟩ := h
  intro ε hε
  refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun q hq hd => ?_⟩
  obtain ⟨hex, hall⟩ := hh q hq (hd.trans_le (min_le_left _ _))
  refine ⟨hex, fun γ hq' hγ t ht => ?_⟩
  calc
    _ ≤ C * Real.exp (-(α * t)) * dist q p := hall γ hq' hγ t ht
    _ ≤ C * 1 * dist q p := by
      gcongr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le ht))
    _ < ε := by
      rw [mul_one, mul_comm]
      exact (lt_div_iff₀ hC).mp (hd.trans_le (min_le_right _ _))

theorem LocallyExponentiallyStable.locallyAsymptoticallyStable (h : LocallyExponentiallyStable D sol p) :
    LocallyAsymptoticallyStable D sol p := by
  refine ⟨h.lyapunovStable, ?_⟩
  obtain ⟨δ, hδ, C, _, α, hα, hall⟩ := h
  refine ⟨δ, hδ, fun q hq hd => ?_⟩
  obtain ⟨hex, hb⟩ := hall q hq hd
  refine ⟨hex, fun γ hγ₀ hγ => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hs : Tendsto (fun t : ℝ => α * t) atTop atTop := Tendsto.const_mul_atTop hα tendsto_id
  have he : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hz : Tendsto (fun t : ℝ => C * Real.exp (-(α * t)) * dist q p) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (he.const_mul C).mul_const (dist q p)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hz.eventually_lt_const hε] with t ht hlt
  exact (hb γ hγ₀ hγ t ht).trans_lt hlt

end CQL
