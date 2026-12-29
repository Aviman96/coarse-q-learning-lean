module

public import CQL.Dynamics.CompetitiveNormalized
import CQL.Dynamics.JointEulerTracking
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strictness on compact invariant sets of the normalized system

A zero of the variance has a row-wise constant drift, hence the same
drift on each component of the co-occurrence graph. The exact solution
is a line with exponential parametrization. The preimages required by
equality invariance make every nonstationary such line unbounded.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Set Filter
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def together (i j : S) : Prop := ∃ ω : Menu T.support, i ∈ ω.val ∧ j ∈ ω.val

theorem drift_component (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0)
    {i j : S} (h : Relation.EqvGen (together T) i j) :
    normalizedDrift T β v i = normalizedDrift T β v j := by
  induction h with
  | rel i j h =>
    obtain ⟨ω,hi,hj⟩ := h
    exact (variance_zero T β v hβ hz ω i hi).trans (variance_zero T β v hβ hz ω j hj).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem drift_assessment (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0) (a : ℝ) :
    assessment T β (v + a • normalizedDrift T β v) = assessment T β v := by
  have he : logitProfile T.support β (v + a • normalizedDrift T β v) =
      logitProfile T.support β v := by
    refine Subtype.ext (policy_shift T β v _ ?_)
    intro ω i hi
    simp only [Pi.smul_apply,smul_eq_mul,rowMean]
    rw [variance_zero T β v hβ hz ω i hi,rowMean,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have f : ∀ w, assessment T β w = fun i => profileRewardMass T
      (logitProfile T.support β w) i / selectionMass T (logitProfile T.support β w) i :=
    fun _ => rfl
  rw [f,f v,he]

def zeroLine (t s : ℝ) : Valuation S :=
  v + (1 - Real.exp (t-s)) • normalizedDrift T β v

theorem zeroLine_derivative (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0) (t s : ℝ) :
    HasDerivAt (zeroLine T β v t) (normalizedDrift T β (zeroLine T β v t s)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  have he : HasDerivAt (fun r => 1 - Real.exp (t-r)) (Real.exp (t-s)) s := by
    simpa using (((hasDerivAt_id' s).const_sub t).exp.const_sub 1)
  apply ((he.mul_const (normalizedDrift T β v i)).const_add (v i)).congr_deriv
  change Real.exp (t-s) * normalizedDrift T β v i =
    assessment T β (zeroLine T β v t s) i - zeroLine T β v t s i
  simp only [zeroLine,drift_assessment T β v hβ hz]
  simp only [normalizedDrift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem zeroLine_preimage (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0)
    {p : Valuation S} {t : ℝ} (ht : 0 ≤ t) (he : normalizedFlow T β t p = v) :
    p = zeroLine T β v t 0 := by
  let f := fun s => normalizedFlow T β s p
  let g := zeroLine T β v t
  have hf := normalizedFlow_trajectory T β p
  have hfc : ContinuousOn f (Icc 0 t) := hf.continuousOn.mono Icc_subset_Ici_self
  have hgc : ContinuousOn g (Icc 0 t) :=
    fun s _ => (zeroLine_derivative T β v hβ hz t s).continuousAt.continuousWithinAt
  have hcomp := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hgc)
  obtain ⟨L,hL⟩ := lipschitz_on_compact_in_open isOpen_univ
    (contDiff_normalizedDrift T β).contDiffOn hcomp (subset_univ _)
  have heq : f t = g t := by simp [f,g,zeroLine,he]
  have hu := ODE_solution_unique_of_mem_Icc_left (v := fun _ => normalizedDrift T β)
    (s := fun _ => _) (a := 0) (b := t) (fun _ _ => hL)
    hfc (fun s hs => ((hf s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt)
    (fun s hs => Or.inl (mem_image_of_mem f ⟨hs.1.le,hs.2⟩))
    hgc (fun s _ => (zeroLine_derivative T β v hβ hz t s).hasDerivWithinAt)
    (fun s hs => Or.inr (mem_image_of_mem g ⟨hs.1.le,hs.2⟩)) heq
  exact (normalizedFlow_zero T β p).symm.trans (hu (left_mem_Icc.mpr ht))

theorem equilibrium_of_invariance (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0)
    {K : Set (Valuation S)} (hc : IsCompact K)
    (hi : ∀ t ≥ 0, normalizedFlow T β t '' K = K) (hv : v ∈ K) : IsSVE T β v := by
  apply (normalizedDrift_eq_zero_iff T β v).mp
  by_contra hn
  have hn' := norm_pos_iff.mpr hn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun p => p - v) K by fun_prop)
  have hpos : 0 ≤ B := (norm_nonneg _).trans (hB v hv)
  let t := B / ‖normalizedDrift T β v‖ + 1
  have ht : 0 ≤ t := add_nonneg (div_nonneg hpos hn'.le) zero_le_one
  obtain ⟨p,hp,he⟩ : v ∈ normalizedFlow T β t '' K := by rwa [hi t ht]
  have h := hB p hp
  rw [zeroLine_preimage T β v hβ hz ht he,zeroLine,sub_zero,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs] at h
  have hlt : B / ‖normalizedDrift T β v‖ < |1 - Real.exp t| := by
    have hu := Real.add_one_le_exp t
    have hl := neg_le_abs (1 - Real.exp t)
    dsimp [t] at *
    linarith
  exact (not_lt.mpr h) ((div_lt_iff₀ hn').mp hlt)

end CQL.Competitive
