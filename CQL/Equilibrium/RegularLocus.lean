module

public import CQL.Equilibrium.ClassShift
public import CQL.Equilibrium.Elementary
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.GDelta.Basic

/-!
# Measurability of regular fibers

The valuation projection can range over the entire vector space. Project
one closed ball at a time to obtain a countable union of closed sets.
-/
@[expose] public section
noncomputable section
namespace CQL.Regularity
open Set Metric
variable {S : Type*} [Fintype S] [DecidableEq S] (H : MenuSupport S)

abbrev Input (H : MenuSupport S) := Parameters H × Valuation S

private theorem mass_continuous (ω : Menu H) :
    Continuous (fun x : Input H => x.1.mass ω) :=
  (continuous_apply ω).comp (continuous_subtype_val.comp
    ((parametersHomeomorphProd H).continuous.fst.comp continuous_fst))

private theorem payoff_continuous (ω : Menu H) (i : S) (hi : i ∈ ω.val) :
    Continuous (fun x : Input H => payoff0 ⟨H,x.1⟩ ω.val i) := by
  have h (x : Input H) := payoff0_of_mem (⟨H,x.1⟩ : ReducedTree S) ω.property hi
  simp_rw [h]
  exact (continuous_apply (⟨ω,⟨i,hi⟩⟩ : Incidence H)).comp
    ((parametersHomeomorphProd H).continuous.snd.comp continuous_fst)

variable (β : Sensitivity)

private theorem prob_continuous (ω : Menu H) (i : S) :
    Continuous (fun x : Input H => logit β x.2 ω.val i) :=
  (continuous_choiceProfile_entry ω i).comp
    ((continuous_logitProfile_joint H).comp (continuous_snd.prodMk continuous_const))

private theorem propensity_continuous (i : S) :
    Continuous (fun x : Input H => propensity ⟨H,x.1⟩ β x.2 i) := by
  simp only [propensity,selectionMass,logitProfile]
  apply continuous_finsetSum
  intro ω _
  exact (mass_continuous H ω).mul (prob_continuous H β ω i)

theorem assessment_continuous :
    Continuous (fun x : Input H => assessment ⟨H,x.1⟩ β x.2) := by
  refine continuous_pi fun i => Continuous.div ?_ (propensity_continuous H β i)
    (fun x => (propensity_pos ⟨H,x.1⟩ β x.2 i).ne')
  simp only [rewardMass,profileRewardMass,logitProfile]
  apply continuous_finsetSum
  intro ω hω
  exact ((mass_continuous H ω).mul (prob_continuous H β ω i)).mul
      (payoff_continuous H ω i (mem_menusFor.mp hω))

theorem determinant_continuous :
    Continuous (fun x : Input H => LinearMap.det (normalizedJacobian ⟨H,x.1⟩ β x.2)) := by
  simp_rw [← LinearMap.det_toMatrix']
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Input H =>
    fderiv ℝ (assessment ⟨H,x.1⟩ β) x.2 (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i)
  apply Continuous.sub _ continuous_const
  simp_rw [assessment_partial_eq_sum]
  refine (continuous_const.div (propensity_continuous H β i)
    (fun x => (propensity_pos ⟨H,x.1⟩ β x.2 i).ne')).mul ?_
  apply continuous_finsetSum
  intro ω hω
  exact (((mass_continuous H ω).mul (prob_continuous H β ω i)).mul (prob_continuous H β ω j)).mul
      (((continuous_apply i).comp (assessment_continuous H β)).sub
        (payoff_continuous H ω i (mem_menusFor.mp hω)))

theorem regular_isGδ : IsGδ {p : Parameters H | Regular ⟨H,p⟩ β} := by
  let Z := {x : Input H | IsSVE ⟨H,x.1⟩ β x.2 ∧ ¬ RegularAt ⟨H,x.1⟩ β x.2}
  have closed : IsClosed Z := by
    simp only [Z,RegularAt,ne_eq,not_not,Set.ofPred_and]
    exact (isClosed_eq continuous_snd (assessment_continuous H β)).inter
      (isClosed_eq (determinant_continuous H β) continuous_const)
  let Z' (n : ℕ) := {x : Parameters H × ↥(closedBall (0 : Valuation S) n) | (x.1,x.2.val) ∈ Z}
  have hc (n : ℕ) : IsClosed (Prod.fst '' Z' n) := by
    let _ := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Valuation S) (n : ℝ))
    apply isClosedMap_fst_of_compactSpace
    exact closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq : {p : Parameters H | Regular ⟨H,p⟩ β} = ⋂ n : ℕ, (Prod.fst '' Z' n)ᶜ := by
    ext p
    rw [Set.mem_ofPred_eq,mem_iInter]
    constructor
    · rintro hr n ⟨⟨q,v⟩,hv,rfl⟩
      exact hv.2 (hr _ hv.1)
    · intro good v hv
      by_contra hn
      obtain ⟨n,h⟩ := exists_nat_gt ‖v‖
      have mem : v ∈ closedBall (0 : Valuation S) (n : ℝ) := mem_closedBall_zero_iff.mpr h.le
      exact good n ⟨⟨p,⟨v,mem⟩⟩,⟨hv,hn⟩,rfl⟩
  rw [eq]
  exact IsGδ.iInter_of_isOpen fun n => (hc n).isOpen_compl

end CQL.Regularity
