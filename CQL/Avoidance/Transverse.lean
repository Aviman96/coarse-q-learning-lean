module

public import CQL.Avoidance.Physical
public import CQL.Math.LeftObservation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith

/-!
# An expanding observation distinguishes some menu and class pair

This argument also applies when all rewards are deterministic. If
every mean outcome had the same image, then the observation of the
drift would be affine with derivative minus the observation. That
is impossible for an expanding left observation.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

def outcome (i : I) (r : ℝ) : Pair I := (Pi.single i 1,Pi.single i r)

def prediction (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) : Pair I :=
  (propensity T β v,rewardMass T β v)

theorem prediction_eq (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    prediction T β v = ∑ i, ∑ w ∈ menusFor T.support i,
      (T.parameters.mass w * logit β v w.val i) • outcome i (payoff0 T w.val i) := by
  apply Prod.ext <;> funext i
  · simp [prediction,propensity,selectionMass,logitProfile,outcome,Prod.fst_sum,
      Finset.sum_apply,Pi.single_apply,mul_ite]
  · simp [prediction,rewardMass,profileRewardMass,logitProfile,outcome,Prod.snd_sum,
      Finset.sum_apply,Pi.single_apply,mul_ite]

variable {T : ReducedTree I} {β : Sensitivity} {p : Pair I}
    {L : Obs (Pair I)} {z : ℂ}

theorem flat_prediction (b : ℂ)
    (h : ∀ i w, i ∈ (w : Menu T.support).val → L (outcome i (payoff0 T w.val i)) = b)
    (β : Sensitivity) (v : Valuation I) : L (prediction T β v) = b := by
  rw [prediction_eq, map_sum]
  calc
    _ = ∑ i, propensity T β v i • b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, propensity, selectionMass, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [map_smul,h i w (mem_menusFor.mp hw)]
      rfl
    _ = b := by rw [← Finset.sum_smul, sum_propensity,one_smul]

theorem distinguishes (hf : DifferentiableAt ℝ (sufficientDrift T β) p)
    (hL : L ≠ 0) (hz : 0 < z.re)
    (he : ∀ w, L (fderiv ℝ (sufficientDrift T β) p w) = z * L w) :
    ∃ (i : I) (w : Menu T.support), i ∈ w.val ∧
      L (outcome i (payoff0 T w.val i)) ≠ L p := by
  by_contra! h
  have ha : L ∘ sufficientDrift T β = fun w => L p - L w := by
    funext w
    change L (prediction T β (w.2/w.1) - w) = _
    rw [map_sub,flat_prediction (L p) h]
  have hd := (L.hasFDerivAt.comp p hf.hasFDerivAt)
  rw [ha] at hd
  have heq := hd.unique ((hasFDerivAt_const (L p) p (𝕜 := ℝ)).sub L.hasFDerivAt)
  apply hL
  apply ContinuousLinearMap.ext
  intro w
  have hu := DFunLike.congr_fun heq w
  change L (fderiv ℝ (sufficientDrift T β) p w) = 0 - L w at hu
  rw [he] at hu
  have hm : (z+1) * L w = 0 := by rw [add_mul,one_mul,hu]; abel
  have hn : z+1 ≠ 0 := by
    intro hy
    have hh := congrArg Complex.re hy
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
    linarith
  exact (mul_eq_zero.mp hm).resolve_left hn

end CQL.Avoidance
