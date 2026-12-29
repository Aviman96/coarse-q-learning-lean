module

public import CQL.TransverseEscape.MomentData
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Vector martingale convergence and conditional expectation of the limit

December 24, Appendix A, physical p. 59, lines 2627–2652.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
variable {P : Measure Ω} {F : Filtration ℕ mΩ} {n k j : ℕ} {D : ℕ → Ω → E} {K : ℝ}

namespace MomentProof

variable [NormedSpace ℝ E] [IsProbabilityMeasure P] {Y : ℕ → Ω → E} {M : Ω → E}

section Complete

variable [CompleteSpace E]

omit [IsProbabilityMeasure P] in
theorem projected_martingale (h : Martingale Y F P) (L : E →L[ℝ] ℝ) :
    Martingale (fun j => L ∘ Y j) F P := by
  refine ⟨fun i => L.continuous.comp_stronglyMeasurable (h.stronglyMeasurable i),
    fun i j hij => ?_⟩
  exact (L.comp_condExp_comm (h.integrable j)).symm.trans
    ((h.condExp_ae_eq hij).fun_comp L)

/-- Doob's scalar theorem applied to a continuous linear functional. -/
theorem projection_limit (h : Martingale Y F P) {b : ℝ≥0∞}
    (hb : b < ∞) (hY : ∀ j, eLpNorm (Y j) 2 P ≤ b) (L : E →L[ℝ] ℝ) :
    ∀ᵐ x ∂P, Tendsto (fun j => L (Y j x)) atTop
      (𝓝 (F.limitProcess (fun j => L ∘ Y j) P x)) := by
  apply (projected_martingale h L).submartingale.ae_tendsto_limitProcess
  refine lt_of_le_of_lt (b := ENNReal.ofReal ‖L‖ * b) (iSup_le fun j => ?_)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.integrable_comp (h.integrable j)).aestronglyMeasurable
    (.of_forall fun x => L.le_opNorm (Y j x)) 1).trans ?_
  exact mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le one_le_two |>.trans (hY j)) _

/-- Identify the value of the martingale at every deterministic date by
contractivity of conditional expectation in L². -/
theorem conditional_limit (h : Martingale Y F P) (hi : MemLp M 2 P)
    (ht : Tendsto (fun j => eLpNorm (Y j - M) 2 P) atTop (𝓝 0)) (i : ℕ) :
    P[M | F i] =ᵐ[P] Y i := by
  symm
  rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff two_ne_zero]
  have hc : Tendsto (fun j => eLpNorm (P[Y j - M | F i]) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun _ => eLpNorm_condExp_le_eLpNorm _ one_le_two
  have he : ∀ j ≥ i, eLpNorm (P[Y j - M | F i]) 2 P =
      eLpNorm (Y i - P[M | F i]) 2 P := by
    intro j hij
    exact eLpNorm_congr_ae ((condExp_sub (h.integrable j) (hi.integrable one_le_two) _).trans
      ((h.condExp_ae_eq hij).sub (EventuallyEq.refl _ _)))
  exact tendsto_nhds_unique (tendsto_atTop_of_eventually_const he) hc

/-- Conditional Jensen at a later date and the tower property preserve every
initial lower bound on the second moment. -/
theorem second_mono (hi : MemLp M 2 P) (hjk : j ≤ k)
    {Z : Ω → E} (hZ : MemLp Z 2 P) (he : P[M | F k] =ᵐ[P] Z) :
    P[fun x => ‖Z x‖ ^ 2 | F j] ≤ᵐ[P] P[fun x => ‖M x‖ ^ 2 | F j] := by
  have hs : (fun x => ‖P[M | F k] x‖ ^ 2) ≤ᵐ[P] P[fun x => ‖M x‖ ^ 2 | F k] := by
    have hu : Integrable (fun x => ‖M x‖ ^ (2 : ℝ)) P := by
      simpa only [Real.rpow_two] using hi.norm.integrable_sq
    simpa only [Real.rpow_two] using
      Integrable.norm_condExp_rpow_le (m := F k) (p := (2 : ℝ)) one_le_two hu
  have hz : (fun x => ‖Z x‖ ^ 2) ≤ᵐ[P] P[fun x => ‖M x‖ ^ 2 | F k] := by
    filter_upwards [he, hs] with x hx hy
    rw [← hx]
    exact hy
  exact (condExp_mono hZ.norm.integrable_sq integrable_condExp hz).trans
    (condExp_condExp_of_le (F.mono hjk) (F.le k)).le

end Complete

/-- A finite collection of coordinate limits yields the vector limit, with
no choice of a particular orthonormal basis required. -/
theorem vector_limit [FiniteDimensional ℝ E] (h : Martingale Y F P) {b : ℝ≥0∞}
    (hb : b < ∞) (hY : ∀ j, eLpNorm (Y j) 2 P ≤ b) :
    ∃ M : Ω → E, ∀ᵐ x ∂P, Tendsto (fun j => Y j x) atTop (𝓝 (M x)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := (Module.finBasis ℝ E).equivFunL
  let L (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let l (x : Ω) (i : Fin (Module.finrank ℝ E)) :=
    F.limitProcess (fun j => L i ∘ Y j) P x
  refine ⟨fun x => e.symm (l x), ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => projection_limit h hb hY (L i))] with x hx
  have ht : Tendsto (fun j => e (Y j x)) atTop (𝓝 (l x)) := tendsto_pi_nhds.mpr hx
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto (l x)).comp ht

end MomentProof

end CQL.TransverseEscape
