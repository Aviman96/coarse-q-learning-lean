module

public import CQL.BayesianConnections.Independence
public import CQL.Bayesian.Experiment

/-!
# An independent recommendation process on the learning experiment

December Appendix H, lines 9330–9360. The independence assertion uses
the same stream measure as the stochastic stability result. It includes
the complete menu and potential-reward sequences.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CQL.BayesianConnections
open Bayesian Bayesian.Model

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y) (α : Law (Selector T.support))

def environment (D : Model T Y) : Law (Menu T.support × (S → Y)) :=
  outcome ⟨T.parameters.mass,T.parameters.mass_pos,T.parameters.sum_mass⟩
    (fun ω => Law.product (D.actual ω))

/-- The selected entry has the objective plan law (H.4). Testing any
function of the observed pair integrates out the entire unused table. -/
theorem plan_observation (φ : Selector T.support) (f : Menu T.support × Y → ℝ) :
    ∑ d : Draw α Y, (D.experiment α).mass d * f (d.1,d.2.2 (φ d.1).val) =
      ∑ i, (D.objective φ).mass i * f i := by
  refine (D.experiment_eval α (fun ω _ y => f (ω,y)) (fun ω _ => (φ ω).val)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_mul,Law.total,one_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- With recommendations the observed triple has precisely the law
used in the contingent-plan KL problem. -/
theorem contingent_observation (F : Contingent α) (f : α.Live × Menu T.support × Y → ℝ) :
    ∑ d : Draw α Y, (D.experiment α).mass d * f (d.2.1,d.1,d.2.2 (F d.2.1 d.1).val) =
      ∑ i, (D.trueLaw α F).mass i * f i := by
  refine (D.experiment_eval α (fun ω z y => f (z,ω,y)) (fun ω z => (F z ω).val)).trans ?_
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ω _ =>
    Finset.sum_congr rfl fun y _ => ?_
  change T.parameters.mass ω * (α.liveLaw.mass z *
      ((D.actual ω (F z ω).val).mass y * f (z,ω,y))) =
    α.liveLaw.mass z * (T.parameters.mass ω * (D.actual ω (F z ω).val).mass y) * f (z,ω,y)
  ac_rfl

variable [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]
    [MeasurableSpace α.Live] [MeasurableSingletonClass α.Live]
    [MeasurableSpace (Menu T.support × (S → Y))]
    [MeasurableSingletonClass (Menu T.support × (S → Y))]

theorem draw_law :
    (D.experiment α).measure.map (fun d => (d.2.1,d.1,d.2.2)) =
      α.liveLaw.measure.prod (environment D).measure := by
  apply Measure.ext_of_singleton
  rintro ⟨z,ω,y⟩
  have he : (fun d : Draw α Y => (d.2.1,d.1,d.2.2)) ⁻¹' {(z,ω,y)} = {(ω,z,y)} := by
    ext d
    rcases d with ⟨m,w,r⟩
    simp [and_left_comm]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),he,
    Law.singleton,← singleton_prod_singleton,Measure.prod_prod,Law.singleton,Law.singleton,
    ← ENNReal.ofReal_mul (α.liveLaw.nonneg _)]
  exact congrArg ENNReal.ofReal
    (by change T.parameters.mass ω * α.liveLaw.mass z * (Law.product (D.actual ω)).mass y =
          α.liveLaw.mass z * (T.parameters.mass ω * (Law.product (D.actual ω)).mass y)
        ac_rfl)

/-- The signal sequence has the product law of the support-restricted
lottery, independently of all menus and potential rewards. -/
theorem signal_process :
    let P := (D.experiment α).stream
    let Z := fun (x : ℕ → Draw α Y) k => (x k).2.1
    let W := fun (x : ℕ → Draw α Y) k => ((x k).1,(x k).2.2)
    P.map Z = α.liveLaw.stream ∧ P.map W = (environment D).stream ∧
      IndepFun Z W P ∧ iIndepFun (fun k x => Z x k) P := by
  let f : Draw α Y → α.Live := fun d => d.2.1
  let g : Draw α Y → Menu T.support × (S → Y) := fun d => (d.1,d.2.2)
  let μ := (D.experiment α).measure
  have hj : μ.map (fun d => (f d,g d)) = α.liveLaw.measure.prod (environment D).measure :=
    draw_law D α
  have hf : μ.map f = α.liveLaw.measure := by
    have hh := congrArg (Measure.map Prod.fst) hj
    rw [Measure.map_map measurable_fst Measurable.of_discrete,
      Measure.map_fst_prod,measure_univ,one_smul] at hh
    exact hh
  have hg : μ.map g = (environment D).measure := by
    have hh := congrArg (Measure.map Prod.snd) hj
    rw [Measure.map_map measurable_snd Measurable.of_discrete,
      Measure.map_snd_prod,measure_univ,one_smul] at hh
    exact hh
  have hi : IndepFun f g μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,hf,hg]
    exact hj
  refine ⟨?_,?_,independent_streams (D.experiment α) hi,
    (D.experiment α).iid.comp (fun _ => f) (fun _ => Measurable.of_discrete)⟩
  · have hh := Measure.infinitePi_map_pi (fun _ : ℕ => μ) (f := fun _ => f)
      (fun _ => Measurable.of_discrete)
    rw [hf] at hh
    exact hh
  · have hh := Measure.infinitePi_map_pi (fun _ : ℕ => μ) (f := fun _ => g)
      (fun _ => Measurable.of_discrete)
    rw [hg] at hh
    exact hh

end CQL.BayesianConnections
