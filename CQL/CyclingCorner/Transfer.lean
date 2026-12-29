module

public import CQL.CyclingCorner.Corner
public import CQL.Dynamics.LocalContractionStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Physical stability of the corner branch

The assessment reverses the order of the shares and values maps. The
product bound controls this composition as well. Continuity supplies
a contracting ball in valuation space at each finite sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

def StableAt (θ : Θ) (β : Sensitivity) (p : ℝ × ℝ) : Prop :=
  IsSVE θ.tree β (θ.values p) ∧
  LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn θ.tree β) (θ.values p) ∧
  LocallyExponentiallyStable (jointStateDomain Classes) (IsJointTrajectoryOn θ.tree β)
    (θ.values p,propensity θ.tree β (θ.values p))

theorem FixedIn.stable {δ M : ℝ} (h : FixedIn θ β r p) (hr : Rectangle θ r δ M)
    (hs : SmallOn θ β r δ) : StableAt θ β p := by
  let v := θ.values p
  let g := assessment θ.tree β
  have he : shares β v = p := h.fixed
  have hd := (hr.uniform p (h.closed hr.radius)).2.1.hasFDerivAt
  have hd' : HasFDerivAt θ.values (fderiv ℝ θ.values p) (shares β v) := by rw [he]; exact hd
  have hc := hd'.comp v (hasFDerivAt_shares β v)
  rw [show θ.values ∘ shares β = g from funext fun w => (θ.assessment_eq β w).symm] at hc
  have hl : ‖fderiv ℝ g v‖ ≤ 1/2 := by
    rw [hc.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_comm _ _).le.trans (hs.reverse p (h.closed hr.radius)))
  have ht := ((contDiff_assessment θ.tree β).contDiffAt (x := v)).continuousAt_fderiv (by simp)
  have hn : ‖fderiv ℝ g v‖ < 3/4 := hl.trans_lt (by norm_num)
  obtain ⟨ρ,hρ,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (ht.norm.eventually (gt_mem_nhds hn))
  have hm : LipschitzOnWith (3/4 : ℝ≥0) g (closedBall v ρ) := by
    apply (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ => (hasFDerivAt_assessment θ.tree β z).differentiableAt)
    exact fun z hz => (show ‖fderiv ℝ g z‖ < 3/4 from hball hz).le
  exact ⟨h.equilibrium,h.equilibrium.normalized_localExponential_of_contraction
    hρ (by norm_num) hm,h.equilibrium.joint_localExponential_of_contraction hρ (by norm_num) hm⟩

theorem corner_branch (hη : 0 < η) :
    let θ := table (-η)
    ∃ r δ : ℝ, 0 < r ∧ r < 1/4 ∧ 0 < δ ∧
      ∃ q : Sensitivity → ℝ × ℝ, Tendsto q atTop (𝓝 0) ∧
        ∀ᶠ β in atTop, SmallOn θ β r δ ∧ FixedIn θ β r (q β) ∧ StableAt θ β (q β) ∧
          ‖q β‖ ≤ Real.exp (-(β*δ)) := by
  obtain ⟨r,δ,M,hr⟩ := rectangle hη
  let θ := table (-η)
  let q := fun β => Classical.epsilon (FixedIn θ β r)
  have he : ∀ᶠ β in atTop, SmallOn θ β r δ ∧ FixedIn θ β r (q β) ∧ StableAt θ β (q β) ∧
      ‖q β‖ ≤ Real.exp (-(β*δ)) := by
    filter_upwards [hr.shrinks] with β hs
    have hh : FixedIn θ β r (q β) := Classical.epsilon_spec (hs.has_fixed hr.radius)
    have hl := hs.exponential _ (hh.closed hr.radius)
    rw [hh.fixed] at hl
    exact ⟨hs,hh,hh.stable hr hs,hl⟩
  refine ⟨r,δ,hr.radius,hr.small,hr.gap,q,?_,he⟩
  exact squeeze_zero_norm' (he.mono fun _ h => h.2.2.2) (rates hr.gap).1

end Figure
end CQL.Cycling.Robust
