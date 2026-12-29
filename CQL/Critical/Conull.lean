module

public import CQL.Critical.Separated
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Separation at each fixed vector of masses

Use Fubini with the set of action parameters whose scales are all
positive. On this open set the affine action is onto the incidence
payoff space. A null exceptional set of initial payoffs is permitted
before applying the action.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

def GraphConnected (H : MenuSupport S) : Prop :=
  ∀ s t : S, Relation.ReflTransGen (fun i j => i ≠ j ∧ Together H i j) s t

theorem connected_iff (T : ReducedTree S) :
    GraphConnected T.support ↔ HighSingleton.Connected T := by
  have he : Together T.support = fun i j => (pairMenus T i j).Nonempty := by
    funext a b
    simp [Together,Finset.Nonempty]
  rw [GraphConnected,he]
  rfl

def sectionSet (m : PositiveSimplex (Menu H)) := table m ⁻¹' separatedSet H

theorem section_isGδ (m : PositiveSimplex (Menu H)) : IsGδ (sectionSet m) :=
  (separated_isGδ H).preimage (table_continuous m)

theorem section_ae (hc : GraphConnected H)
    (m : PositiveSimplex (Menu H)) (μ : Measure (Incidence H → ℝ))
    [μ.IsAddHaarMeasure] : ∀ᵐ π ∂μ, π ∈ sectionSet m := by
  let Q : (Incidence H → ℝ) → Action S → Prop :=
    fun π p => (∀ i, 0 < p.2 i) → act p.1 p.2 π ∈ sectionSet m
  have hm : MeasurableSet {x : (Incidence H → ℝ) × Action S | Q x.1 x.2} := by
    let V := {x : (Incidence H → ℝ) × Action S | ∀ i, 0 < x.2.2 i}
    have ho : IsOpen V := by
      simp only [V,ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have he : {x : (Incidence H → ℝ) × Action S | Q x.1 x.2} =
        Vᶜ ∪ (fun x => act x.2.1 x.2.2 x.1) ⁻¹' sectionSet m := by
      ext z
      exact imp_iff_not_or
    rw [he]
    exact ho.measurableSet.compl.union
      ((section_isGδ m).measurableSet.preimage act_continuous.measurable)
  have hall : ∀ᵐ π ∂μ, ∀ᵐ p ∂(Measure.addHaar : Measure (Action S)), Q π p := by
    filter_upwards [depends_ae m μ] with π hπ
    exact separated_action ((connected_iff _).mp hc) hπ Measure.addHaar
  have ha : ∀ᵐ p ∂(Measure.addHaar : Measure (Valuation S × Valuation S)), ∀ᵐ π ∂μ, Q π p :=
    (Measure.ae_ae_comm (p := Q) hm).mp hall
  have hd : Dense {p | ∀ᵐ π ∂μ, Q π p} := Measure.dense_of_ae ha
  have hu : ∀ᶠ p : Valuation S × Valuation S in 𝓝 (0,1), ∀ i, 0 < p.2 i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨p,hp,hq⟩ := mem_closure_iff_nhds.mp (hd (0,1)) _ hu
  have h : ∀ᵐ π ∂μ, act p.1 p.2 π ∈ sectionSet m :=
    Eventually.mono hq fun _ hπ => hπ hp
  rw [ae_iff]
  exact act_null μ p.1 p.2 hp (ae_iff.mp h)

theorem section_residual (hc : GraphConnected H) (m : PositiveSimplex (Menu H)) :
    sectionSet m ∈ _root_.residual (Incidence H → ℝ) :=
  residual_of_dense_Gδ (section_isGδ m) (Measure.dense_of_ae (section_ae hc m volume))

end CQL.Critical
