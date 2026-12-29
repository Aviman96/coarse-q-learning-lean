module

public import CQL.Dynamics.ForwardExistence

/-!
# Sufficient-statistic coordinates and their forward solutions

Appendix A, equations (A.3)–(A.4), lines 202–215 (PDF p. 49). Joint states
are ordered as `(v,x)` and sufficient statistics as `(x,y)`, where `y=x*v`.
The smooth identities hold on the ambient positive orthants. Trajectories
carry the additional unit-mass constraint and use the same time parameter.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace CQL

variable {S : Type*}

/-- Historical frequencies and their valuation-weighted reward statistics. -/
def jointToSufficient (z : Valuation S × Valuation S) : Valuation S × Valuation S :=
  (z.2, z.2 * z.1)

/-- Recover valuations by dividing the reward statistic by its own frequency. -/
def sufficientToJoint (w : Valuation S × Valuation S) : Valuation S × Valuation S :=
  (w.2 / w.1, w.1)

theorem sufficientToJoint_jointToSufficient {z : Valuation S × Valuation S}
    (hz : z.2 ∈ positiveFrequencyDomain S) : sufficientToJoint (jointToSufficient z) = z := by
  refine Prod.ext ?_ rfl
  funext s
  exact mul_div_cancel_left₀ _ (mem_positiveFrequencyDomain.mp hz s).ne'

theorem jointToSufficient_sufficientToJoint {w : Valuation S × Valuation S}
    (hw : w.1 ∈ positiveFrequencyDomain S) : jointToSufficient (sufficientToJoint w) = w := by
  refine Prod.ext rfl ?_
  funext s
  exact mul_div_cancel₀ _ (mem_positiveFrequencyDomain.mp hw s).ne'

variable [Fintype S]

theorem contDiff_jointToSufficient : ContDiff ℝ ∞ (@jointToSufficient S) := by
  apply ContDiff.prodMk contDiff_snd
  exact contDiff_snd.mul contDiff_fst

theorem contDiffOn_sufficientToJoint : ContDiffOn ℝ ∞ (@sufficientToJoint S)
    (positiveFrequencyDomain S ×ˢ univ) := by
  apply ContDiffOn.prodMk _ contDiff_fst.contDiffOn
  apply contDiffOn_pi.mpr
  intro s
  exact ContDiffOn.div (by fun_prop) (by fun_prop)
    (fun _ hw => (mem_positiveFrequencyDomain.mp hw.1 s).ne')

theorem differentiableAt_sufficientToJoint {w : Valuation S × Valuation S}
    (hw : w.1 ∈ positiveFrequencyDomain S) : DifferentiableAt ℝ sufficientToJoint w :=
  (contDiffOn_sufficientToJoint.contDiffAt
    (((isOpen_positiveFrequencyDomain S).prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩)).differentiableAt
    (by simp)

@[simp] theorem jointToSufficient_mem_iff (z : Valuation S × Valuation S) :
    jointToSufficient z ∈ sufficientStateDomain S ↔ z ∈ jointStateDomain S :=
  ⟨fun h => ⟨mem_univ _, h.1⟩, fun h => ⟨h.2, mem_univ _⟩⟩

@[simp] theorem sufficientToJoint_mem_iff (w : Valuation S × Valuation S) :
    sufficientToJoint w ∈ jointStateDomain S ↔ w ∈ sufficientStateDomain S :=
  ⟨fun h => ⟨h.2, mem_univ _⟩, fun h => ⟨mem_univ _, h.1⟩⟩

variable [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

/-- The product rule for `y=x*v` takes the actual asynchronous drift to (A.4). -/
theorem fderiv_jointToSufficient_drift (T : ReducedTree S) (β : Sensitivity)
    (z : Valuation S × Valuation S) (hz : z.2 ∈ positiveFrequencyDomain S) :
    fderiv ℝ jointToSufficient z (jointDrift T β z) =
      sufficientDrift T β (jointToSufficient z) := by
  have d := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  rw [show fderiv ℝ jointToSufficient z = _ from d.fderiv, jointToSufficient,
    sufficientDrift_at_weightedValuation T β z.1 hz]
  refine Prod.ext rfl ?_
  funext s
  change z.2 s * (propensity T β z.1 s / z.2 s * normalizedDrift T β z.1 s) +
    z.1 s * (propensity T β z.1 s - z.2 s) = rewardMass T β z.1 s - z.2 s * z.1 s
  have h := propensity_mul_normalizedDrift T β z.1 s
  rw [← mul_assoc, mul_div_cancel₀ _ (mem_positiveFrequencyDomain.mp hz s).ne', h]
  ring

/-- The inverse pushforward uses the derivative of the identity on the open joint orthant. -/
theorem fderiv_sufficientToJoint_drift (T : ReducedTree S) (β : Sensitivity)
    (w : Valuation S × Valuation S) (hw : w.1 ∈ positiveFrequencyDomain S) :
    fderiv ℝ sufficientToJoint w (sufficientDrift T β w) =
      jointDrift T β (sufficientToJoint w) := by
  let z := sufficientToJoint w
  have hz : z.2 ∈ positiveFrequencyDomain S := hw
  have hinv : jointToSufficient z = w := jointToSufficient_sufficientToJoint hw
  have d := ((differentiableAt_sufficientToJoint (w := jointToSufficient z) hz).hasFDerivAt).comp z
    ((contDiff_jointToSufficient.differentiable (by simp) z).hasFDerivAt)
  have he : sufficientToJoint ∘ jointToSufficient =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_univ.prod (isOpen_positiveFrequencyDomain S)).mem_nhds
      (show z ∈ univ ×ˢ positiveFrequencyDomain S from ⟨mem_univ _, hz⟩)] with u hu
    exact sufficientToJoint_jointToSufficient hu.2
  have h := DFunLike.congr_fun (d.unique ((hasFDerivAt_id z).congr_of_eventuallyEq he))
    (jointDrift T β z)
  change fderiv ℝ sufficientToJoint (jointToSufficient z)
    (fderiv ℝ jointToSufficient z (jointDrift T β z)) = jointDrift T β z at h
  rwa [fderiv_jointToSufficient_drift T β z hz, hinv] at h

variable {I : Set ℝ} {z w : ℝ → Valuation S × Valuation S}

theorem IsJointTrajectoryOn.toSufficient (hz : IsJointTrajectoryOn T β z I) :
    IsSufficientTrajectoryOn T β (jointToSufficient ∘ z) I := by
  refine ⟨fun t ht => (jointToSufficient_mem_iff _).2 (hz.1 ht), fun t ht => ?_⟩
  apply ((contDiff_jointToSufficient.differentiable (by simp) (z t)).hasFDerivAt.comp_hasDerivWithinAt
    t (hz.2 t ht)).congr_deriv
  exact fderiv_jointToSufficient_drift T β (z t) (mem_positiveFrequencyDomain.mpr (hz.1 ht).2.1)

theorem IsSufficientTrajectoryOn.toJoint (hw : IsSufficientTrajectoryOn T β w I) :
    IsJointTrajectoryOn T β (sufficientToJoint ∘ w) I := by
  refine ⟨fun t ht => (sufficientToJoint_mem_iff _).2 (hw.1 ht), fun t ht => ?_⟩
  have hp := mem_positiveFrequencyDomain.mpr (hw.1 ht).1.1
  exact ((differentiableAt_sufficientToJoint hp).hasFDerivAt.comp_hasDerivWithinAt
    t (hw.2 t ht)).congr_deriv (fderiv_sufficientToJoint_drift T β (w t) hp)

theorem isJointTrajectoryOn_iff_toSufficient :
    IsJointTrajectoryOn T β z I ↔ IsSufficientTrajectoryOn T β (jointToSufficient ∘ z) I := by
  refine ⟨IsJointTrajectoryOn.toSufficient, fun h => ?_⟩
  have hdom : MapsTo z I (jointStateDomain S) :=
    fun t ht => (jointToSufficient_mem_iff _).1 (h.1 ht)
  have he (u : ℝ) (hu : u ∈ I) : sufficientToJoint (jointToSufficient (z u)) = z u :=
    sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr (hdom hu).2.1)
  refine ⟨hdom, fun t ht => ?_⟩
  exact ((h.toJoint.2 t ht).congr_of_mem (fun u hu => (he u hu).symm) ht).congr_deriv
    (congrArg (jointDrift T β) (he t ht))

theorem isSufficientTrajectoryOn_iff_toJoint :
    IsSufficientTrajectoryOn T β w I ↔ IsJointTrajectoryOn T β (sufficientToJoint ∘ w) I := by
  refine ⟨IsSufficientTrajectoryOn.toJoint, fun h => ?_⟩
  have hdom : MapsTo w I (sufficientStateDomain S) :=
    fun t ht => (sufficientToJoint_mem_iff _).1 (h.1 ht)
  have he (u : ℝ) (hu : u ∈ I) : jointToSufficient (sufficientToJoint (w u)) = w u :=
    jointToSufficient_sufficientToJoint (mem_positiveFrequencyDomain.mpr (hdom hu).1.1)
  refine ⟨hdom, fun t ht => ?_⟩
  exact ((h.toSufficient.2 t ht).congr_of_mem (fun u hu => (he u hu).symm) ht).congr_deriv
    (congrArg (sufficientDrift T β) (he t ht))

/-- Through every interior frequency and every signed reward statistic the sufficient
system has a global forward solution, unique at all nonnegative times. -/
theorem exists_unique_sufficient_forward (T : ReducedTree S) (β : Sensitivity)
    (w₀ : Valuation S × Valuation S) (h₀ : w₀ ∈ sufficientStateDomain S) :
    ∃ w : ℝ → Valuation S × Valuation S, w 0 = w₀ ∧ IsSufficientTrajectoryOn T β w (Ici 0) ∧
      ∀ u, u 0 = w₀ → IsSufficientTrajectoryOn T β u (Ici 0) → EqOn u w (Ici 0) := by
  obtain ⟨z, hz₀, hz, huniq⟩ :=
    exists_unique_joint_forward T β (w₀.2 / w₀.1) ⟨w₀.1, h₀.1⟩
  have hpos := mem_positiveFrequencyDomain.mpr h₀.1.1
  refine ⟨jointToSufficient ∘ z, (congrArg jointToSufficient hz₀).trans
    (jointToSufficient_sufficientToJoint hpos), hz.toSufficient, ?_⟩
  intro u hu₀ hu t ht
  have he := huniq (sufficientToJoint ∘ u) (congrArg sufficientToJoint hu₀) hu.toJoint ht
  exact (jointToSufficient_sufficientToJoint
    (mem_positiveFrequencyDomain.mpr (hu.1 ht).1.1)).symm.trans (congrArg jointToSufficient he)

end CQL
