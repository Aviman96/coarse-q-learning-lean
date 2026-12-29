module

public import CQL.Avoidance.Avoidance
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Variation on the whole expanding dual spectral subspace

An observation killed by a product of expanding factors is allowed
to mix distinct eigenvalues or generalized eigenvectors. Flatness of
the mean menu outcomes would force the dual eigenvalue -1.
-/

@[expose] public section
noncomputable section
namespace CQL.GenericSelection
open Set Filter MeasureTheory
open scoped Topology
open Isolation Avoidance Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def ExpandingObservation (J : Module.End ℝ E) (L : Obs E) : Prop :=
  ∃ r : Multiset ℂ, (∀ z ∈ r, 0 < z.re) ∧ aeval (pull J) (factors r) L = 0

theorem single {J : Module.End ℝ E} {L : Obs E} {z : ℂ}
    (hz : 0 < z.re) (h : pull J L = z • L) : ExpandingObservation J L := by
  refine ⟨{z},by simpa using hz,?_⟩
  simp [factors,h]

theorem separated {J : Module.End ℝ E} {L : Obs E}
    (h : ExpandingObservation J L) (hf : pull J L = -L) : L = 0 := by
  obtain ⟨r,hr,he⟩ := h
  induction r using Multiset.induction_on generalizing L with
  | empty => simpa [factors] using he
  | cons z r ih =>
    have hn : (-1:ℂ) - z ≠ 0 := by
      intro hx
      have hh := congrArg Complex.re (sub_eq_zero.mp hx)
      have hz := hr z (Multiset.mem_cons_self ..)
      simp only [Complex.neg_re,Complex.one_re] at hh
      linarith
    have hu := remove_factor J L z r he
    rw [hf,← neg_one_smul ℂ L,← sub_smul,map_smul] at hu
    exact ih hf (fun w hw => hr w (Multiset.mem_cons_of_mem hw))
      ((smul_eq_zero.mp hu).resolve_left hn)

variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : ReducedTree I} {β : Sensitivity} {v : Valuation I} {L : Obs (Pair I)}

def derivative (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :=
  (fderiv ℝ (sufficientDrift T β) (stationary T β v)).toLinearMap

theorem detects (h : ExpandingObservation (derivative T β v) L) (hn : L ≠ 0) :
    ∃ (i : I) (w : Menu T.support), i ∈ w.val ∧
      L (outcome i (payoff0 T w.val i)) ≠ L (stationary T β v) := by
  by_contra! hflat
  let p := stationary T β v
  have ha : L ∘ sufficientDrift T β = fun w => L p - L w := by
    funext w
    change L (prediction T β (w.2/w.1) - w) = _
    rw [map_sub,flat_prediction (L p) hflat]
  have hd := L.hasFDerivAt.comp p ((stationary_smooth T β v).differentiableAt
    (by simp)).hasFDerivAt
  rw [ha] at hd
  have he := hd.unique ((hasFDerivAt_const (L p) p (𝕜 := ℝ)).sub L.hasFDerivAt)
  apply hn
  apply separated h
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun he w
  change L (fderiv ℝ (sufficientDrift T β) p w) = 0 - L w at hw
  rw [zero_sub] at hw
  exact hw

def variation (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) (L : Obs (Pair I)) : ℝ :=
  ∑ i, ∑ m ∈ menusFor T.support i, T.parameters.mass m * logit β v m.val i *
    ‖L (outcome i (payoff0 T m.val i) - prediction T β v)‖ ^ 2

theorem variation_pos (hv : IsSVE T β v)
    (h : ExpandingObservation (derivative T β v) L) (hn : L ≠ 0) :
    0 < variation T β v L := by
  obtain ⟨i,w,hi,hu⟩ := detects h hn
  have hp (j : I) (m : Menu T.support) (hm : m ∈ menusFor T.support j) :
      0 < T.parameters.mass m * logit β v m.val j :=
    mul_pos (T.parameters.mass_pos _) ((logit_pos_iff ..).mpr (mem_menusFor.mp hm))
  have hs := mem_menusFor.mpr hi
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun m hm =>
    mul_nonneg (hp j m hm).le (sq_nonneg _)) ⟨i,Finset.mem_univ _,?_⟩
  refine Finset.sum_pos' (fun m hm => mul_nonneg (hp i m hm).le (sq_nonneg _))
    ⟨w,hs,mul_pos (hp i w hs) (sq_pos_of_pos (norm_pos_iff.mpr ?_))⟩
  rw [equilibrium_prediction hv,map_sub]
  exact sub_ne_zero.mpr hu

theorem variation_nonvacuous (hv : IsSVE T β v) (he : expanding T β v) :
    ∃ L, L ≠ 0 ∧ ExpandingObservation (derivative T β v) L ∧ 0 < variation T β v L := by
  obtain ⟨z,hz,hr⟩ := he
  obtain ⟨l,hl,he⟩ := sufficient_observation hv hz
  have ha : ExpandingObservation (derivative T β v) l :=
    single hr (ContinuousLinearMap.ext he)
  exact ⟨l,hl,ha,variation_pos hv ha hl⟩

end CQL.GenericSelection
