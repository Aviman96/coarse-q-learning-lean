module

public import CQL.Equilibrium.RegularLocus
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Generic regularity in payoff families admitting class-wise translations

For any given payoff table, almost all class shifts are regular by Sard.
Exchange the two quantifiers by Fubini, then fix one shift. Translation
invariance removes it from the full-dimensional measure on the family.
-/
@[expose] public section
noncomputable section
namespace CQL.Regularity
open Set MeasureTheory Filter

variable {S : Type*} [Fintype S] [DecidableEq S] (H : MenuSupport S)

def constSpace : Submodule ℝ (Incidence H → ℝ) where
  carrier := {π | ∀ i : S, ∃ b : ℝ, ∀ (ω : Menu H) (hi : i ∈ ω.val),
    2 ≤ ω.val.card → π ⟨ω,⟨i,hi⟩⟩ = b}
  zero_mem' := fun _ => ⟨0,fun _ _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b,fun ω hi hc => congrArg₂ (· + ·) (ha ω hi hc) (hb ω hi hc)⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨c*a,fun ω hi hc => congrArg (c * ·) (ha ω hi hc)⟩

theorem mem_constSpace (p : Parameters H) :
    p.payoff ∈ constSpace H ↔ ConstantCompetitivePayoffs ⟨H,p⟩ :=
  (ConstantCompetitivePayoffs.iff_incidence (⟨H,p⟩ : ReducedTree S)).symm

theorem lift_mem (u : Valuation S) : lift H u ∈ constSpace H :=
  fun i => ⟨u i, fun _ _ _ => rfl⟩

structure Family (H : MenuSupport S) where
  space : Submodule ℝ (Incidence H → ℝ)
  admitShift : ∀ u, lift H u ∈ space

def constant : Family H := ⟨constSpace H,lift_mem H⟩
def unrestricted : Family H := ⟨⊤,fun _ => Submodule.mem_top⟩

variable {H} (P : Family H)

def Family.move : Valuation S →ₗ[ℝ] P.space := (lift H).codRestrict P.space P.admitShift

def Family.table (m : PositiveSimplex (Menu H)) (p : P.space) : Parameters H :=
  (parametersEquivProd H).symm (m,p.val)

theorem Family.continuous_table :
    Continuous (fun x : PositiveSimplex (Menu H) × P.space => P.table x.1 x.2) :=
  (parametersHomeomorphProd H).symm.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

variable (m : PositiveSimplex (Menu H)) (β : Sensitivity)

def Family.fixed : Set P.space := {p | Regular ⟨H,P.table m p⟩ β}

theorem Family.fixed_isGδ : IsGδ (P.fixed m β) :=
  (regular_isGδ H β).preimage (P.continuous_table.comp (continuous_const.prodMk continuous_id))

theorem Family.fixed_ae (μ : Measure P.space) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, p ∈ P.fixed m β := by
  let Q : P.space → Valuation S → Prop := fun p u => p + P.move (-u) ∈ P.fixed m β
  have hm : MeasurableSet {x : P.space × Valuation S | Q x.1 x.2} := by
    have hc : Continuous (fun x : P.space × Valuation S => x.1 + P.move (-x.2)) :=
      continuous_fst.add (P.move.continuous_of_finiteDimensional.comp continuous_snd.neg)
    exact (P.fixed_isGδ m β).measurableSet.preimage hc.measurable
  have hall : ∀ᵐ p ∂μ, ∀ᵐ u : Valuation S, Q p u :=
    .of_forall fun p => regular_ae_translate ⟨H,P.table m p⟩ β
  obtain ⟨u,hu⟩ := ((Measure.ae_ae_comm (p := Q) hm).mp hall).exists
  rw [ae_iff] at hu ⊢
  rw [← measure_preimage_add_right μ (P.move (-u))]
  exact hu

theorem Family.fixed_residual : P.fixed m β ∈ residual P.space := by
  apply residual_of_dense_Gδ (P.fixed_isGδ m β)
  exact Measure.dense_of_ae (P.fixed_ae m β Measure.addHaar)

end CQL.Regularity
