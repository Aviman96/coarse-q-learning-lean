module

public import CQL.Core.ObjectiveReduction
public import CQL.Core.Assessment

/-!
# Constant assessments from objective alternative means

Appendix A, Proposition A.8, lines 458–467 (PDF p. 52). With homogeneous
means in a class, every implementation of that class has its common mean.
For the finest partition, an active class has exactly one objective alternative.
-/

@[expose] public section

noncomputable section

namespace CQL

variable {A S : Type*} [DecidableEq A] [DecidableEq S]

/-- Every stochastic row on the representatives of a homogeneous class yields its common mean. -/
theorem physicalMean_of_class_mean {ρ : A → S} (K : WithinClassKernel ρ) (μ : A → ℝ)
    {s : S} {c : ℝ} (hc : ∀ a, ρ a = s → μ a = c) {ψ : PhysicalMenu A} (hs : s ∈ ψ.val.image ρ) :
    physicalMean K μ ψ s = c := by
  calc
    _ = ∑ a ∈ representatives ρ ψ s, K.weight ψ s a * c :=
      Finset.sum_congr rfl fun a ha => congrArg (K.weight ψ s a * ·) (hc a (Finset.mem_filter.mp ha).2)
    _ = c := by rw [← Finset.sum_mul, K.sum_one ψ s hs, one_mul]

namespace ObjectiveModel

variable [Fintype A] [Fintype S] (D : ObjectiveModel A S)

/-- Homogeneity of a single original class gives a constant reduced incidence
payoff in every supported menu containing this class. -/
theorem reduced_incidence_mean_of_class_mean {s : D.ActiveClass} {c : ℝ}
    (hc : ∀ a, D.classOf a = s.val → D.mean a = c) {ω : Finset D.ActiveClass}
    (hω : ω ∈ D.reducedSupport.menus) (hs : s ∈ ω) : payoff0 D.reducedTree ω s = c := by
  rw [payoff0_of_mem D.reducedTree hω hs]
  change (∑ ψ ∈ D.fiber ω, D.mass ψ * physicalMean D.implementation D.mean ψ s.val) / D.fiberMass ω = c
  apply (div_eq_iff ((D.mem_reducedSupport _).1 hω).ne').2
  rw [mul_comm c, fiberMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  have hmem : s ∈ D.classMenu ψ := by
    rw [(D.mem_fiber _ _).1 hψ]
    exact hs
  rw [physicalMean_of_class_mean D.implementation D.mean hc ((D.mem_classMenu _ _).1 hmem)]

/-- The selected class's conditional reward mean is constant at all valuations. -/
theorem assessment_of_class_mean {s : D.ActiveClass} {c : ℝ}
    (hc : ∀ a, D.classOf a = s.val → D.mean a = c) (β : Sensitivity) (v : Valuation D.ActiveClass) :
    assessment D.reducedTree β v s = c := by
  rw [assessment_eq_weightedSum]
  calc
    _ = ∑ ω ∈ menusFor D.reducedTree.support s, conditionalWeight D.reducedTree β v s ω * c :=
      Finset.sum_congr rfl fun ω hω => congrArg (conditionalWeight D.reducedTree β v s ω * ·)
        (D.reduced_incidence_mean_of_class_mean hc ω.property (mem_menusFor.mp hω))
    _ = c := by rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]

/-- The homogeneous-class benchmark identifies the whole constant assessment vector. -/
theorem assessment_of_homogeneous (c : Valuation S) (hc : ∀ a, D.mean a = c (D.classOf a))
    (β : Sensitivity) (v : Valuation D.ActiveClass) :
    assessment D.reducedTree β v = fun s => c s.val :=
  funext fun _ => D.assessment_of_class_mean (fun a ha => (hc a).trans (congrArg c ha)) β v

/-- Under the finest partition every active label has a unique objective
alternative, and its mean is the assessment at every finite sensitivity and valuation. -/
theorem assessment_of_finest (hρ : Function.Injective D.classOf) (s : D.ActiveClass) :
    ∃! a : A, D.classOf a = s.val ∧ ∀ (β : Sensitivity) (v : Valuation D.ActiveClass),
      assessment D.reducedTree β v s = D.mean a := by
  obtain ⟨ψ, _, hs⟩ := (D.mem_activeLabels _).1 s.property
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
  refine ⟨a, ⟨ha, fun β v => D.assessment_of_class_mean (fun b hb => ?_) β v⟩, ?_⟩
  · exact congrArg D.mean (hρ (hb.trans ha.symm))
  · exact fun b hb => hρ (hb.1.trans ha.symm)

end ObjectiveModel

end CQL
