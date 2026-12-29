module

public import CQL.Math.StoppedEulerComparison
public import CQL.Dynamics.JointEulerTracking
public import CQL.Dynamics.JointSemiflow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates up to and including a possible first exit

December 24, A.10, lines 2517–2552, physical p. 58. Work on the actual
mesh in sufficient coordinates, comparing to the image of the joint flow.
The compact and the horizon determine the constant before any dates,
paths, noise bounds or step bounds are specified.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology NNReal

namespace CQL.TimeMesh

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S

/-- A quantitative bound on a finite mesh window. The hypothesis on the
path in K ends strictly before m. Only the comparison orbit and the states
at which the drift is evaluated enter the compact localization. -/
theorem jointStoppedEulerBound (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    {K : Set E} (hK : IsCompact K) (hD : K ⊆ jointStateDomain S) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C > (0 : ℝ), ∀ (z noise : ℕ → E) (n m : ℕ) (η δ : ℝ),
      n ≤ m → M.time m - M.time n ≤ b → 0 ≤ η → 0 ≤ δ →
      z n ∈ K → (∀ j ∈ Finset.Ico n m, z j ∈ K) →
      (∀ j ∈ Finset.Ico n m, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
        M.step j • sufficientDrift T β (jointToSufficient (z j)) + (noise (j+1) - noise j)) →
      (∀ j ∈ Finset.Icc n m, ‖noise j - noise n‖ ≤ η) →
      (∀ j ∈ Finset.Ico n m, M.step j ≤ δ) →
      dist (jointToSufficient (z m))
        (jointToSufficient (jointFlow T β (M.time m - M.time n) (z n))) ≤ C * (η + δ) := by
  let P := @jointToSufficient S
  let U : Set E := positiveFrequencyDomain S ×ˢ univ
  let J := (fun w : ℝ × E => jointFlow T β w.1 w.2) '' (Icc 0 b ×ˢ K)
  have hJ : IsCompact J := (isCompact_Icc.prod hK).image_of_continuousOn
    (jointFlow_continuousOn_compact T β b hK hD)
  have hJD : J ⊆ jointStateDomain S := by
    rintro _ ⟨w,hw,rfl⟩
    exact jointFlow_mem T β (hD hw.2) hw.1.1
  let H := P '' (K ∪ J)
  have hH : IsCompact H := (hK.union hJ).image contDiff_jointToSufficient.continuous
  have hHU : H ⊆ U := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨mem_positiveFrequencyDomain.mpr ((union_subset hD hJD) hv).2.1,mem_univ _⟩
  have ho : IsOpen U := (isOpen_positiveFrequencyDomain S).prod isOpen_univ
  obtain ⟨L,hL⟩ := lipschitz_on_compact_in_open ho (contDiffOn_sufficientDrift T β) hH hHU
  obtain ⟨B,hB⟩ := hH.exists_bound_of_continuousOn
    ((contDiffOn_sufficientDrift T β).continuousOn.mono hHU)
  let A := max 0 B
  have hA : 0 ≤ A := le_max_left _ _
  have field (w : E) (hw : w ∈ H) : ‖sufficientDrift T β w‖ ≤ A :=
    (hB w hw).trans (le_max_right _ _)
  refine ⟨((L:ℝ) + L*A) * b * Real.exp (L*b) + 1, by positivity, ?_⟩
  intro z noise n m η δ hnm ht hη hδ hn hloc he hnoise hstep
  let Y := fun u => P (jointFlow T β u (z n))
  have hy : ∀ u ∈ Icc 0 b, Y u ∈ H ∧
      HasDerivWithinAt Y (sufficientDrift T β (Y u)) (Icc 0 b) u := by
    intro u hu
    exact ⟨⟨_,Or.inr ⟨(u,z n),⟨hu,hn⟩,rfl⟩,rfl⟩,
      ((jointFlow_trajectory T β (hD hn)).toSufficient.2 u hu.1).mono Icc_subset_Ici_self⟩
  have hzero : Y 0 = P (z n) := by dsimp [Y]; rw [jointFlow_zero T β (hD hn)]
  have err := M.stopped_euler_error (sufficientDrift T β) hL hA field hb
    (add_nonneg hη hδ) (add_nonneg hη hδ) (P ∘ z) noise Y hnm ht hzero hy
    (fun j hj => ⟨_,Or.inl (hloc j hj),rfl⟩) he
    (fun j hj => (hstep j hj).trans (le_add_of_nonneg_left hη))
    (fun j hj => (hnoise j hj).trans (le_add_of_nonneg_right hδ))
  exact err.trans_eq (by ring)

/-- Make the stopped estimate small on every subwindow of a late tail.
The signed noise is bounded relative to just one anchor date n and may
oscillate on the tail. No convergence of that noise is required here. -/
theorem jointStoppedEulerTracking (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    {K : Set E} (hK : IsCompact K) (hD : K ⊆ jointStateDomain S) {b : ℝ} (hb : 0 ≤ b)
    (hM : Tendsto M.step atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, (∀ j ≥ n, M.step j ≤ 1) ∧
      ∀ z noise : ℕ → E,
      (∀ j, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
        M.step j • sufficientDrift T β (jointToSufficient (z j)) + (noise (j+1) - noise j)) →
      (∀ l ≥ n, ‖noise l - noise n‖ ≤ η) →
      ∀ k ≥ n, ∀ m ≥ k, M.time m - M.time k ≤ b →
      z k ∈ K → (∀ j ∈ Finset.Ico k m, z j ∈ K) →
      dist (jointToSufficient (z m))
        (jointToSufficient (jointFlow T β (M.time m - M.time k) (z k))) < ε := by
  obtain ⟨C,hC,hbound⟩ := M.jointStoppedEulerBound T β hK hD hb
  let η := ε / (4*C)
  have hη : 0 < η := div_pos hε (by positivity)
  have hsmall : C*(2*η + η) < ε := by
    have h : η*(4*C) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hM.eventually_lt_const (lt_min one_pos hη))
  refine ⟨η,hη,N,fun n hn => ⟨fun j hj => (lt_min_iff.mp (hN j (hn.trans hj))).1.le,?_⟩⟩
  intro z noise he hnoise k hk m hm htime hstart hloc
  have hdiff (j : ℕ) (hj : j ∈ Finset.Icc k m) : ‖noise j - noise k‖ ≤ 2*η := by
    rw [← dist_eq_norm, two_mul]
    refine (dist_triangle _ (noise n) _).trans (add_le_add ?_ ?_)
    · rw [dist_eq_norm]
      exact hnoise j (hk.trans (Finset.mem_Icc.mp hj).1)
    · rw [dist_comm, dist_eq_norm]
      exact hnoise k hk
  exact (hbound z noise k m (2*η) η hm htime (by positivity) hη.le hstart hloc
    (fun j _ => he j) hdiff (fun j hj => (lt_min_iff.mp
      (hN j (hn.trans (hk.trans (Finset.mem_Ico.mp hj).1)))).2.le)).trans_lt hsmall

end CQL.TimeMesh
