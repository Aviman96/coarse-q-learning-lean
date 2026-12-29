module

public import CQL.Welfare.MixedLimits
public import CQL.Welfare.ObjectiveExample
public import CQL.Welfare.RelabeledLimits
import all CQL.Welfare.ObjectiveExample
import Mathlib.Tactic.NormNum

/-!
# Physical realization of the mixed branch of F.12

December 24, lines 6803–6817, 6851–6864. There are four physical
alternatives and three retained classes. Both observations of C are
recorded in one harmonic average. No new learning rule is used.
-/

@[expose] public section
noncomputable section
open CQL.Probability Filter MeasureTheory
open scoped Topology
namespace CQL.ConflictingMenus.Mixed
open Label CQL.ConflictingMenus.Alternative

def rewardMean : Alternative → ℝ
  | a₀ => 3/5
  | b₀ => 2/3
  | cH => 1
  | cL => 0

def laws : RewardLaws Alternative where
  law a := Measure.dirac (rewardMean a)
  probability _ := by infer_instance

abbrev objective (K : WithinClassKernel classOf) : ObjectiveModel Alternative Label :=
  { illustration.objective K with mean := rewardMean }

variable (K : WithinClassKernel classOf)

theorem moments : RewardMoments (objective K) laws 1 := by
  refine ⟨fun _ => integrable_dirac (by simp), fun a => ?_, fun _ => integral_dirac _ _⟩
  change (∫ r : ℝ, r^2 ∂Measure.dirac (rewardMean a)) ≤ 1
  rw [integral_dirac]
  cases a <;> norm_num [rewardMean]

theorem physical_means :
    physicalMean K rewardMean physicalAC A = 3/5 ∧ physicalMean K rewardMean physicalAC C = 1 ∧
    physicalMean K rewardMean physicalBC B = 2/3 ∧ physicalMean K rewardMean physicalBC C = 0 :=
  ⟨mean_singleton K rewardMean _ _ _ representatives_eq.1,
    mean_singleton K rewardMean _ _ _ representatives_eq.2.1,
    mean_singleton K rewardMean _ _ _ representatives_eq.2.2.1,
    mean_singleton K rewardMean _ _ _ representatives_eq.2.2.2⟩

abbrev labels : (objective K).ActiveClass ≃ Label := illustration.activeEquiv K

theorem reduced_mass_eq (ω : Finset (objective K).ActiveClass) :
    mass0 (objective K).reducedTree ω = mass0 tree ((objective K).originalMenu ω) :=
  illustration.reduced_mass_eq K ω

theorem reduced_payoff_eq {ω : Finset (objective K).ActiveClass}
    {s : (objective K).ActiveClass} (hω : ω ∈ (objective K).reducedSupport.menus) (hs : s ∈ ω) :
    payoff0 (objective K).reducedTree ω s = payoff0 tree ((objective K).originalMenu ω) s.val := by
  let D := objective K
  let ν := D.originalMenu ω
  have hmenus : ν = ac ∨ ν = bc := (illustration.reduced_support_iff K ω).mp hω
  have hsmem : s.val ∈ ν := Finset.mem_map.mpr ⟨s, hs, rfl⟩
  rw [ObjectiveModel.reduced_incidence_mean _ hω hs, ← ObjectiveModel.reduced_mass0, reduced_mass_eq]
  change (∑ ψ : PhysicalMenu Alternative with ψ.val.image classOf = ν,
    illustration.physicalMass ψ * physicalMean K rewardMean ψ s.val) /
      mass0 illustration.tree ν = payoff0 tree ν s.val
  rw [illustration.sum_original_fiber, illustration.tree_mass0]
  obtain ⟨hA, hCH, hB, hCL⟩ := physical_means K
  rcases hmenus with h | h
  · rw [h] at hsmem ⊢
    have hc : s.val = A ∨ s.val = C := by simpa [ac] using hsmem
    rcases hc with he | he <;> simp [he, ac_ne_bc.symm, hA, hCH, illustration.p_pos.ne']
  · rw [h] at hsmem ⊢
    have hc : s.val = B ∨ s.val = C := by simpa [bc] using hsmem
    rcases hc with he | he <;> simp [he, ac_ne_bc, hB, hCL, (sub_pos.mpr illustration.p_lt_one).ne']

theorem relabel : TableRelabel (objective K).reducedTree tree (labels K) := by
  have menus (w : Finset (objective K).ActiveClass) :
      w.image (labels K) = (objective K).originalMenu w := by
    change w.image (fun s => s.val) = w.map (Function.Embedding.subtype _)
    rw [Finset.map_eq_image]
    rfl
  exact ⟨fun w => (menus w).symm ▸ reduced_mass_eq K w,
    fun w s hs => (menus w.val).symm ▸ reduced_payoff_eq K w.property hs⟩

local instance : MeasurableSpace Alternative := ⊤
local instance : MeasurableSpace Label := ⊤

variable
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Draws Ω Alternative Label} {β : Sensitivity} {κ : Prior Label} {v₀ : Valuation Label}

/-- Joint harmonic convergence and actual average payoff, for each fixed
finite nonnegative sensitivity and all priors. -/
theorem learning (sample : ObjectiveSampling (objective K) laws X P β κ v₀) :
    ∃ c : ℝ, (∀ v, IsSVE tree β v ↔ v = scores c) ∧
      ∀ᵐ x ∂P,
        Tendsto (jointObservationState (objective K) X κ v₀ x) atTop
          (𝓝 (scores c ∘ labels K, propensity (objective K).reducedTree β (scores c ∘ labels K))) ∧
        Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
          (𝓝 (welfare tree (logitProfile support β (scores c)))) := by
  obtain ⟨c, hc, _⟩ := equilibrium β
  have hp := (hc (scores c)).mpr rfl
  have conv := sample.converges_of_relabeled_stability (moments K) (relabel K) _
    (stability β _ hp).2.2.1
  exact ⟨c, hc, sample.relabeled_reward_limit (moments K) (relabel K) hp conv⟩

end CQL.ConflictingMenus.Mixed
