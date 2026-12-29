module

public import CQL.Welfare.IllustrationStability
public import CQL.Welfare.IllustrationLimit
public import CQL.Welfare.ObjectiveExample
public import CQL.Welfare.RelabeledLimits
import Mathlib.Tactic.NormNum

/-!
# Physical realization of the strict branch of F.12

December 24, lines 6803–6813 and 6818–6820. Specialize the historical
four-alternative example and recover the physical convergence and realized
payoff in the ordinary library. Compare the independent application in
Audit/December/transport/rg17/Bridges.lean.
-/

@[expose] public section
noncomputable section
open CQL.Probability Filter MeasureTheory
open scoped Topology
namespace CQL.ConflictingMenus.Illustration

def laws : RewardLaws Alternative where
  law := illustration.rewardLaw
  probability a := by
    change IsProbabilityMeasure (Measure.dirac (illustration.reward a))
    infer_instance

variable (K : WithinClassKernel classOf)

theorem moments : RewardMoments (illustration.objective K) laws 1 := by
  refine ⟨fun _ => integrable_dirac (by simp), fun a => ?_, illustration.objective_mean K⟩
  change (∫ r : ℝ, r^2 ∂Measure.dirac (illustration.reward a)) ≤ 1
  rw [integral_dirac]
  cases a <;> norm_num [Family.reward, illustration]

theorem relabel :
    TableRelabel (illustration.objective K).reducedTree illustration.tree (illustration.activeEquiv K) := by
  have menus (w : Finset (illustration.objective K).ActiveClass) :
      w.image (illustration.activeEquiv K) = (illustration.objective K).originalMenu w := by
    change w.image (fun s => s.val) = w.map (Function.Embedding.subtype _)
    rw [Finset.map_eq_image]
    rfl
  exact ⟨fun w => (menus w).symm ▸ illustration.reduced_mass_eq K w,
    fun w s hs => (menus w.val).symm ▸ illustration.reduced_payoff_eq K w.property hs⟩

local instance : MeasurableSpace Alternative := ⊤
local instance : MeasurableSpace Label := ⊤

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Draws Ω Alternative Label} {β : Sensitivity} {κ : Prior Label} {v₀ : Valuation Label}

theorem learning (sample : ObjectiveSampling (illustration.objective K) laws X P β κ v₀) :
    ∃ c : ℝ, (∀ v, IsSVE illustration.tree β v ↔ v = illustration.scores c) ∧
      ∀ᵐ x ∂P,
        let D := illustration.objective K
        let v := illustration.scores c ∘ illustration.activeEquiv K
        Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v, propensity D.reducedTree β v)) ∧
        Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
          (𝓝 (welfare illustration.tree (logitProfile support β (illustration.scores c)))) := by
  obtain ⟨c, hc, _⟩ := equilibrium β
  have hp := (hc (illustration.scores c)).mpr rfl
  have conv := sample.converges_of_relabeled_stability (moments K) (relabel K) _
    (stability β _ hp).2.2.1
  exact ⟨c, hc, sample.relabeled_reward_limit (moments K) (relabel K) hp conv⟩

end CQL.ConflictingMenus.Illustration
