module

public import CQL.NormalLearning.Moments

/-!
# Concentration about a possibly moving mean

For each finite history, control the mass outside the box about the
posterior mean. A finite union bound works on any retained labels.
The mean need not converge, and the bound is under the subjective law.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace CQL.NormalLearning

variable {S : Type*} [Fintype S] [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

theorem tail_bound (k : ℕ) (s : S) {ε : ℝ} (hε : 0 < ε) :
    posterior v κ v₀ c r k {u | ε ≤ |u s - estimate v κ v₀ c r k s|} ≤
      ENNReal.ofReal (uncertainty v κ v₀ c r k s / ε ^ 2) := by
  let B := {t : ℝ | ε ≤ |t - estimate v κ v₀ c r k s|}
  have hB : MeasurableSet B :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have he : posterior v κ v₀ c r k {u | ε ≤ |u s - estimate v κ v₀ c r k s|} =
      belief v κ v₀ c r k s B :=
    (Measure.map_apply (μ := posterior v κ v₀ c r k) (measurable_pi_apply (X := fun _ : S => ℝ) s) hB).symm
  rw [he]
  unfold B estimate uncertainty
  rw [belief_eq]
  exact meas_ge_le_variance_div_sq (memLp_id_gaussianReal' 2 (by simp)) hε

theorem concentration {I : Type*} [Fintype I] (label : I → S)
    (h : ∀ i, Tendsto (fun k => uncertainty v κ v₀ c r k (label i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => posterior v κ v₀ c r k
      {u | ∃ i, ε ≤ |u (label i) - estimate v κ v₀ c r k (label i)|}) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => ∑ i, ENNReal.ofReal
      (uncertainty v κ v₀ c r k (label i) / ε ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ => ENNReal.tendsto_ofReal ((h i).div_const (ε ^ 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun k => ?_
  rw [Set.ofPred_exists]
  exact (measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun i _ => tail_bound v κ v₀ c r k (label i) hε)

end CQL.NormalLearning
