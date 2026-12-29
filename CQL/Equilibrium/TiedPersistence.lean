module

public import CQL.Equilibrium.TiedFixedPoint
public import CQL.Equilibrium.StablePersistence
import all CQL.Equilibrium.ClosestPersistence

/-!
# Closest-loss persistence under the December definition of strictness

B.6, December 24, lines 3439–3474 and the deterministic conclusions
of Main Theorem 2 at lines 612–632. Different supported menus may
have different winning labels tied in valuation. No stochastic
capture assertion is made in this module.
-/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped NNReal Topology
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}

/-- Select a single branch on the full tail of finite real sensitivities.
The choice below the threshold is immaterial. -/
theorem TiedBounds.stable_branch (h : TiedBounds T u a r η C)
    (hc : IsClosestConsistent T u) : HasStableSVEBranch T u := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.eventual_solution hc)
  let z (β : Sensitivity) := if hβ : b ≤ β then (hb β hβ).choose else u
  have branch (β : Sensitivity) (hβ : b ≤ β) :
      z β ∈ ball u r ∧ IsSVE T β (z β) ∧ (∀ y ∈ ball u r, IsSVE T β y → y = z β) ∧
      ‖z β-u‖ ≤ 2 * Real.exp (-((β : ℝ)*(η/2))) ∧
      LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (z β) ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
        (z β, propensity T β (z β)) := by
    simpa only [z, dite_eq_left hβ] using (hb β hβ).choose_spec
  refine ⟨ball u r, ball_mem_nhds u h.radius_pos, b, 2, η/2,
    by norm_num, half_pos h.rate_pos, z, ?_, branch⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (sensitivity_exp_neg (half_pos h.rate_pos) 2)
  filter_upwards [eventually_ge_atTop b] with β hβ
  exact (dist_eq_norm _ _).trans_le (branch β hβ).2.2.2.1

theorem HasStableSVEBranch.isLSVE (h : HasStableSVEBranch T u) : IsLSVE T u := by
  obtain ⟨_, _, b, _, _, _, _, z, hz, hfix⟩ := h
  let seq (n : ℕ) : Sensitivity := b+n
  have hinf : Tendsto seq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : Sensitivity) ≤ b+n from
      le_add_of_nonneg_left (show 0 ≤ b from zero_le)) tendsto_natCast_atTop_atTop
  refine ⟨seq, z ∘ seq, hinf, fun n => ?_, hz.comp hinf⟩
  exact (hfix (seq n) (show b ≤ b+n from le_add_of_nonneg_right (by positivity))).2.1

/-- B.6 at an ordinary valuation equilibrium. There is no separation
assumption between the scores of labels winning different menus. -/
theorem MenuWiseStrict.closestPersistence (hm : MenuWiseStrict T.support u) (he : u ∈ veSet T) :
    (IsLSVE T u ↔ IsClosestConsistent T u) ∧ (IsClosestConsistent T u → HasStableSVEBranch T u) := by
  obtain ⟨_, _, _, _, _, h⟩ := hm.tied_estimates he
  exact ⟨⟨h.necessity, fun hc => (h.stable_branch hc).isLSVE⟩, h.stable_branch⟩

end CQL
