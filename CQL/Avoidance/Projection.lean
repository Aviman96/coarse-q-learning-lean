module

public import CQL.Avoidance.Physical
public import CQL.Math.LeftObservation
public import CQL.Dynamics.LocalCorrespondence
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Transporting an expanding left observation to sufficient statistics

Differentiate the change-of-variables identity at a zero. The term
involving the derivative of the variable linear transformation
vanishes there. No diagonalizability or hyperbolicity is required.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation
open scoped Topology ContDiff
variable {I : Type*} [Fintype I]

def stationary [DecidableEq I] (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :=
  jointToSufficient (v,propensity T β v)

theorem invert_at {q : Pair I} (hq : q.2 ∈ positiveFrequencyDomain I) (w : Pair I) :
    fderiv ℝ sufficientToJoint (jointToSufficient q)
      (fderiv ℝ jointToSufficient q w) = w := by
  have hh := ((differentiableAt_sufficientToJoint (w := jointToSufficient q) hq).hasFDerivAt).comp q
    ((contDiff_jointToSufficient.differentiable (by simp) q).hasFDerivAt)
  have he : sufficientToJoint ∘ jointToSufficient =ᶠ[𝓝 q] id := by
    filter_upwards [(isOpen_univ.prod (isOpen_positiveFrequencyDomain I)).mem_nhds
      (show q ∈ univ ×ˢ positiveFrequencyDomain I from ⟨mem_univ _, hq⟩)] with u hu
    exact sufficientToJoint_jointToSufficient hu.2
  exact DFunLike.congr_fun (hh.unique ((hasFDerivAt_id q).congr_of_eventuallyEq he)) w

variable [DecidableEq I] {T : ReducedTree I} {β : Sensitivity} {v : Valuation I}

theorem stationary_pos (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    (stationary T β v).1 ∈ positiveFrequencyDomain I :=
  mem_positiveFrequencyDomain.mpr (propensity_pos T β v)

theorem stationary_zero (hv : IsSVE T β v) :
    sufficientDrift T β (stationary T β v) = 0 := by
  let x : PositiveSimplex I := ⟨_,propensity_mem_positiveSimplex T β v⟩
  have hz : jointDrift T β (v,propensity T β v) = 0 :=
    (jointDrift_eq_zero_iff T β v x).mpr ⟨hv,rfl⟩
  rw [stationary,← fderiv_jointToSufficient_drift T β _ (stationary_pos T β v),hz,map_zero]

theorem stationary_smooth (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    ContDiffAt ℝ ∞ (sufficientDrift T β) (stationary T β v) :=
  (contDiffOn_sufficientDrift T β).contDiffAt (((isOpen_positiveFrequencyDomain I).prod
    isOpen_univ).mem_nhds ⟨stationary_pos T β v,mem_univ _⟩)

theorem intertwines (hv : IsSVE T β v) (w : Pair I) :
    let p := stationary T β v
    (fderiv ℝ sufficientToJoint p (fderiv ℝ (sufficientDrift T β) p w)).1 =
      normalizedJacobian T β v (fderiv ℝ sufficientToJoint p w).1 := by
  let p := stationary T β v
  have hp := stationary_pos T β v
  have hU := ((isOpen_positiveFrequencyDomain I).prod isOpen_univ).mem_nhds
    (show p ∈ positiveFrequencyDomain I ×ˢ univ from ⟨hp,mem_univ _⟩)
  have hc := contDiffOn_sufficientToJoint.contDiffAt hU
  have hd := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hu := (stationary_smooth T β v).differentiableAt (by simp)
  have he : (fun y => fderiv ℝ sufficientToJoint y (sufficientDrift T β y)) =ᶠ[𝓝 p]
      jointDrift T β ∘ sufficientToJoint := by
    filter_upwards [hU] with y hy
    exact fderiv_sufficientToJoint_drift T β y hy.1
  have hj : DifferentiableAt ℝ (jointDrift T β) (sufficientToJoint p) :=
    ((contDiffOn_jointDrift T β).contDiffAt
      ((isOpen_univ.prod (isOpen_positiveFrequencyDomain I)).mem_nhds
        ⟨mem_univ _,hp⟩)).differentiableAt (by simp)
  have hq : sufficientToJoint p = (v,propensity T β v) :=
    sufficientToJoint_jointToSufficient hp
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hd hu,stationary_zero hv,map_zero,add_zero,
    fderiv_comp _ hj (hc.differentiableAt (by simp)),hq] at hh
  have hw := DFunLike.congr_fun hh w
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    fderiv_jointDrift_at_equilibrium T β v hv] at hw
  exact congrArg Prod.fst hw

theorem sufficient_observation (hv : IsSVE T β v) {z : ℂ}
    (hz : z ∈ (normalizedJacobian T β v).charpoly.aroots ℂ) :
    ∃ L : Obs (Pair I), L ≠ 0 ∧
      ∀ w, L (fderiv ℝ (sufficientDrift T β) (stationary T β v) w) = z * L w := by
  obtain ⟨l,hl,he⟩ := LinearStability.left_observation _ hz
  let q := (v,propensity T β v)
  let p := stationary T β v
  let L : Obs (Pair I) := l.comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (fderiv ℝ sufficientToJoint p))
  refine ⟨L,?_,?_⟩
  · intro hn
    apply hl
    apply ContinuousLinearMap.ext
    intro w
    have hh := DFunLike.congr_fun hn (fderiv ℝ jointToSufficient q (w,0))
    change l (fderiv ℝ sufficientToJoint (jointToSufficient q)
      (fderiv ℝ jointToSufficient q (w,0))).1 = 0 at hh
    rw [invert_at (stationary_pos T β v)] at hh
    exact hh
  · intro w
    have hh := intertwines hv w
    exact (congrArg l hh).trans (DFunLike.congr_fun he (fderiv ℝ sufficientToJoint p w).1)

end CQL.Avoidance
