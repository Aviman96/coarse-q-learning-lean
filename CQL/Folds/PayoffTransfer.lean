module

public import CQL.Folds.ClosedTest
public import CQL.Equilibrium.PayoffGenericity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transferring the action estimate to every fixed mass vector

Fubini provides a single affine transformation for which almost every
payoff table passes the test. The transformation can be chosen with
all scales positive. Its inverse exists on the entire incidence space.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Filter Set MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def table (m : PositiveSimplex (Menu H)) (π : Incidence H → ℝ) : Parameters H :=
  (parametersHomeomorphProd H).symm (m,π)

theorem table_continuous (m : PositiveSimplex (Menu H)) :
    Continuous (table m) :=
  (parametersHomeomorphProd H).symm.continuous.comp (continuous_const.prodMk continuous_id)

def fixed (m : PositiveSimplex (Menu H)) := table m ⁻¹' goodSet H

theorem fixed_isGδ (m : PositiveSimplex (Menu H)) : IsGδ (fixed m) :=
  (good_isGδ H).preimage (table_continuous m)

theorem act_continuous :
    Continuous (fun x : (Incidence H → ℝ) × Valuation S × Valuation S => act x.2.1 x.2.2 x.1) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : (Incidence H → ℝ) × Valuation S × Valuation S =>
    x.2.2 i.2.val * x.1 i + x.2.1 i.2.val)
  fun_prop

theorem act_surjective (c l : Valuation S) (hl : ∀ i, 0 < l i) :
    Function.Surjective (act (H := H) c l) := by
  intro π
  refine ⟨fun i => (π i - c i.2.val)/l i.2.val,?_⟩
  funext i
  rw [act,mul_div_cancel₀ _ (hl _).ne',sub_add_cancel]

theorem act_null (μ : Measure (Incidence H → ℝ)) [μ.IsAddHaarMeasure]
    (c l : Valuation S) (hl : ∀ i, 0 < l i) {N : Set (Incidence H → ℝ)}
    (hn : μ (act c l ⁻¹' N) = 0) : μ N = 0 := by
  have hd : Differentiable ℝ (act (H := H) c l) := by
    apply differentiable_pi.mpr
    intro i
    exact (differentiable_const _).mul (differentiable_apply i) |>.add (differentiable_const _)
  have he := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    hd.differentiableOn hn
  rwa [image_preimage_eq _ (act_surjective c l hl)] at he

theorem fixed_ae (m : PositiveSimplex (Menu H)) (μ : Measure (Incidence H → ℝ))
    [μ.IsAddHaarMeasure] : ∀ᵐ π ∂μ, π ∈ fixed m := by
  let Q : (Incidence H → ℝ) → Valuation S × Valuation S → Prop :=
    fun π p => act p.1 p.2 π ∈ fixed m
  have hm : MeasurableSet {x : (Incidence H → ℝ) × Valuation S × Valuation S | Q x.1 x.2} :=
    (fixed_isGδ m).measurableSet.preimage act_continuous.measurable
  have hall : ∀ᵐ π ∂μ, ∀ᵐ p ∂(Measure.addHaar : Measure (Valuation S × Valuation S)), Q π p :=
    .of_forall fun π => ae_action ⟨H,table m π⟩ Measure.addHaar
  have ha : ∀ᵐ p ∂(Measure.addHaar : Measure (Valuation S × Valuation S)), ∀ᵐ π ∂μ, Q π p :=
    (Measure.ae_ae_comm (p := Q) hm).mp hall
  have hd : Dense {p | ∀ᵐ π ∂μ, Q π p} := Measure.dense_of_ae ha
  have hu : ∀ᶠ p : Valuation S × Valuation S in 𝓝 (0,1), ∀ i, 0 < p.2 i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨p,hp,hq⟩ := mem_closure_iff_nhds.mp (hd (0,1)) _ hu
  rw [ae_iff]
  exact act_null μ p.1 p.2 hp (ae_iff.mp hq)

theorem fixed_residual (m : PositiveSimplex (Menu H)) :
    fixed m ∈ _root_.residual (Incidence H → ℝ) :=
  residual_of_dense_Gδ (fixed_isGδ m) (Measure.dense_of_ae (fixed_ae m volume))

end CQL.Folds
