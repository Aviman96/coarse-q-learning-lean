module

public import CQL.JointCycle.Projection
import Mathlib.Analysis.Convex.Contractible

/-!
# Internal chains on the filtered-frequency square

Equality invariance supplies complete orbits on the compact joint
set. The existing discrepancy bounds on such orbits give exact
reconstruction in both charts, even when the path giving rise to
the limit set never visited the invariant plane.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem SourceData.source_field (h : SourceData θ β V) :
    PeriodRegion.SourceField Square (θ.field β) (shares β V) := by
  have hc : Convex ℝ Square := (convex_Ioo (0:ℝ) 1).prod (convex_Ioo 0 1)
  have : ContractibleSpace Square := hc.contractibleSpace ⟨_,shares_mem β V⟩
  exact ⟨isOpen_Ioo.prod isOpen_Ioo,inferInstanceAs (SimplyConnectedSpace Square),
    θ.analyticOnNhd_field β,shares_mem β V,θ.zero_of_sve h.equilibrium,fun _ _ => h.only,
    h.positive⟩

namespace Θ
variable (θ : Θ)

def reconstruct (q : ℝ × ℝ) : Joint := sufficientToJoint (θ.plane q)

theorem reconstruct_project (h : HasCompactJointOrbits θ.tree β K) (hz : z ∈ K) :
    θ.reconstruct (θ.project z) = z := by
  apply Prod.ext
  · exact (θ.values_eq (θ.project_mem h hz)).symm.trans (θ.values_project h hz)
  · exact θ.freq_project (h.domain hz)

theorem project_reconstruct (q : ℝ × ℝ) : θ.project (θ.reconstruct q) = q :=
  θ.project_plane q

theorem reconstruct_sve (hv : IsSVE θ.tree β V) :
    θ.reconstruct (shares β V) = (V,propensity θ.tree β V) := by
  apply Prod.ext
  · exact (θ.values_eq (shares_mem β V)).symm.trans ((θ.sve_iff β V).mp hv).symm
  · exact (θ.propensity_eq β V).symm

def reducedFlow (β : Sensitivity) (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  θ.project (jointFlow θ.tree β t (θ.reconstruct q))

theorem reduction (hk : IsJointChainSet θ.tree β K) (hz : z ∈ K) (t : ℝ) :
    θ.reducedFlow β t (θ.project z) = θ.project (jointFlow θ.tree β t z) := by
  have ho := HasCompactJointOrbits.of_invariant hk.compact hk.domain hk.invariant
  rw [reducedFlow,θ.reconstruct_project ho hz]

theorem internal (hk : IsJointChainSet θ.tree β K) :
    PlanarChains.Internal Square (θ.field β) (θ.project '' K) (θ.reducedFlow β) := by
  have ho := HasCompactJointOrbits.of_invariant hk.compact hk.domain hk.invariant
  have hc := project_chains (Ψ := θ.reducedFlow β) hk.compact
    θ.continuous_project.continuousOn (fun _ hz t _ => θ.reduction hk hz t) hk.chain
  refine PlanarChains.internal_of_chains (hk.compact.image θ.continuous_project)
    (hk.nonempty.image _) (image_subset_iff.mpr (fun _ hz => θ.project_mem ho hz)) ?_ hc
  rintro _ ⟨w,hw,rfl⟩
  have he := θ.reduction hk hw
  refine ⟨by rw [he,jointFlow_zero _ _ (hk.domain hw)],?_⟩
  rw [show (fun t => θ.reducedFlow β t (θ.project w)) =
    θ.project ∘ (fun t => jointFlow θ.tree β t w) from funext he]
  intro t ht
  change HasDerivWithinAt _ (θ.field β (θ.project (jointFlow θ.tree β t w))) _ _
  rw [field,θ.values_project ho (hk.flow_mem hw ht)]
  exact θ.project_derivWithin (jointFlow_trajectory _ _ (hk.domain hw)) ht

end Θ
end CQL.Cycling.Robust
