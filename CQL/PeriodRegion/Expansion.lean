module

public import CQL.PeriodRegion.Orbit
public import CQL.Quotient.NonlinearSource

/-!
# An expanding sublevel excludes recurrent points other than the source

The positive quadratic form applies on a fixed neighborhood. A single
positive return to a point in it would multiply its value by a factor
strictly greater than one.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {F : (ℝ × ℝ) → ℝ × ℝ} {D : Set (ℝ × ℝ)} {e x : ℝ × ℝ}

theorem source_isolated (R : PlanarSource.Repeller F e) :
    ∀ᶠ z in 𝓝 e, z ∈ returning D F → z = e := by
  filter_upwards [R.neighborhood] with z hz
  rintro ⟨p,hp,f,h₀,h₁,_,hd⟩
  rw [uIcc_of_le hp.le] at hd
  have hh : R.P.value (f p-e) < R.ε := by rw [h₁]; exact hz
  have h := R.backward_bound hp.le hd hh
  rw [h₀,h₁,sub_zero] at h
  by_contra hn
  have hv := R.P.value_pos (sub_ne_zero.mpr hn)
  have he : 1 < Real.exp (R.P.rate*p) := Real.one_lt_exp_iff.mpr (mul_pos R.P.rate_pos hp)
  exact (lt_mul_of_one_lt_left hv he).not_ge h

theorem source_separated (R : PlanarSource.Repeller F e) :
    e ∉ closure (interior (returning D F)) := by
  have h := source_isolated (D := D) R
  have hn : e ∉ interior (returning D F) := by
    intro he
    have hh := h.and (show ∀ᶠ z in 𝓝 e, z ∈ returning D F from mem_interior_iff_mem_nhds.mp he)
    obtain ⟨z,⟨hs,hz⟩,hne⟩ :=
      ((hh.filter_mono (nhdsWithin_le_nhds (s := {e}ᶜ))).and self_mem_nhdsWithin).exists
    exact hne (hs hz)
  intro he
  obtain ⟨z,hs,hz⟩ := mem_closure_iff_nhds.mp he _ h
  exact hn ((hs (interior_subset hz)) ▸ hz)

end CQL.PeriodRegion
