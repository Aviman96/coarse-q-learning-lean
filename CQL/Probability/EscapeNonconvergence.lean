module

public import CQL.Probability.EscapeAvoidance
public import CQL.Welfare.CompactCrossNonconvergence

/-!
# Equilibrium nonconvergence under the original sampling assumptions

The same open relative neighborhood and finite lower threshold work
before fixing the probability space, prior, starting values or law.
The probability-one set may depend on all of that fixed data.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust
open Probability

universe a s w

variable {I : Type*} [Fintype I] [DecidableEq I] {U : ReducedTree I}
  {e : I ≃ Classes} {θ : Θ} {β : Sensitivity} {v : Valuation I}

/-- Sufficient coordinates of a relabeled equilibrium, with class weights
given by its own endogenous choice propensities. -/
theorem escapePoint_relabel (ht : TableRelabel U θ.tree e) (hv : IsSVE U β v) :
    jointToSufficient (TableRelabel.state e (v, propensity U β v)) =
      θ.escapePoint (shares β (v ∘ e.symm)) := by
  let V := v ∘ e.symm
  let p := shares β V
  have he : propensity U β v ∘ e.symm = θ.freq p := by
    rw [show θ.freq p = propensity θ.tree β V from (θ.propensity_eq β V).symm]
    funext j
    have hj := ht.propensity_eq β v (e.symm j)
    rw [e.apply_symm_apply] at hj
    exact hj.symm
  have hV : V = θ.values p := (θ.sve_iff β V).mp ((ht.sve_iff β v).mp hv)
  have hp : p ∈ Square := shares_mem β V
  change (propensity U β v ∘ e.symm, (propensity U β v ∘ e.symm) * V) =
    (θ.freq p, θ.weighted p)
  rw [he, hV, θ.values_eq hp]
  exact Prod.ext rfl (funext fun j => mul_div_cancel₀ _ (θ.freq_pos hp j).ne')

theorem equilibrium_nonconvergence_of_escape
    (h : ∀ V, IsSVE θ.tree β V → EscapeBounds θ β (shares β V)) :
    EquilibriumNonconvergence.{a,s,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ ht hs hm v hv
  have he := h _ ((ht.sve_iff β v).mp hv)
  filter_upwards [he.physical_avoidance ht hs hm] with x hx hc
  apply hx
  rw [← escapePoint_relabel ht hv]
  exact ((contDiff_jointToSufficient.continuous.comp
    (TableRelabel.state_continuous e)).tendsto _).comp hc

theorem uniform_equilibrium_nonconvergence :
    ∃ V : Set Θ, IsOpen V ∧ plus ∈ V ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ V, ∀ β ≥ c, EquilibriumNonconvergence.{a,s,w} θ β := by
  obtain ⟨V,hV,hplus,c,hc,h⟩ := uniform_escape_drift
  exact ⟨V,hV,hplus,c,hc,fun θ hθ β hβ =>
    equilibrium_nonconvergence_of_escape (h θ hθ β hβ).2⟩

end CQL.Cycling.Robust
