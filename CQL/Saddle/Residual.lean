module

public import CQL.Saddle.FullMeasure
public import CQL.Folds.PayoffTransfer
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Generic nonresonance with probabilities fixed

Use the same incidence-wise Fubini transport as for distinct critical
levels. A single pivot suffices here on any menu support, so the proof
needs no connectivity or irreducibility hypothesis.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}

def safeSection (m : PositiveSimplex (Menu H)) := table m ⁻¹' safeSet H

theorem safeSection_isGδ (m : PositiveSimplex (Menu H)) : IsGδ (safeSection m) :=
  (safe_isGδ H).preimage (table_continuous m)

theorem safeSection_ae
   (m : PositiveSimplex (Menu H)) (μ : Measure (Incidence H → ℝ))
    [μ.IsAddHaarMeasure] : ∀ᵐ π ∂μ, π ∈ safeSection m := by
  let Q : (Incidence H → ℝ) → (Valuation S × Valuation S) → Prop :=
    fun π p => (∀ i, 0 < p.2 i) → act p.1 p.2 π ∈ safeSection m
  have hm : MeasurableSet {x : (Incidence H → ℝ) × (Valuation S × Valuation S) | Q x.1 x.2} := by
    let V := {x : (Incidence H → ℝ) × (Valuation S × Valuation S) | ∀ i, 0 < x.2.2 i}
    have ho : IsOpen V := by
      simp only [V,ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have he : {x : (Incidence H → ℝ) × (Valuation S × Valuation S) | Q x.1 x.2} =
        Vᶜ ∪ (fun x => act x.2.1 x.2.2 x.1) ⁻¹' safeSection m := by
      ext z
      exact imp_iff_not_or
    rw [he]
    exact ho.measurableSet.compl.union
      ((safeSection_isGδ m).measurableSet.preimage act_continuous.measurable)
  have hall : ∀ᵐ π ∂μ, ∀ᵐ p ∂(Measure.addHaar : Measure (Valuation S × Valuation S)), Q π p := by
    filter_upwards [depends_ae m μ] with π hπ
    filter_upwards [passes_action hπ Measure.addHaar] with p hp
    exact fun _ => hp
  have ha : ∀ᵐ p ∂(Measure.addHaar : Measure (Valuation S × Valuation S)), ∀ᵐ π ∂μ, Q π p :=
    (Measure.ae_ae_comm (p := Q) hm).mp hall
  have hd : Dense {p | ∀ᵐ π ∂μ, Q π p} := Measure.dense_of_ae ha
  have hu : ∀ᶠ p : Valuation S × Valuation S in 𝓝 (0,1), ∀ i, 0 < p.2 i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨p,hp,hq⟩ := mem_closure_iff_nhds.mp (hd (0,1)) _ hu
  have h : ∀ᵐ π ∂μ, act p.1 p.2 π ∈ safeSection m :=
    Eventually.mono hq fun _ hπ => hπ hp
  rw [ae_iff]
  exact act_null μ p.1 p.2 hp (ae_iff.mp h)

theorem safeSection_residual (m : PositiveSimplex (Menu H)) :
    safeSection m ∈ _root_.residual (Incidence H → ℝ) :=
  residual_of_dense_Gδ (safeSection_isGδ m) (Measure.dense_of_ae (safeSection_ae m volume))

end CQL.Saddle
