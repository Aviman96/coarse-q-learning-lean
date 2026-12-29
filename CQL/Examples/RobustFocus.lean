module

public import CQL.Examples.RobustFocusReverse
public import CQL.Examples.RobustFocusSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform source and both linear instabilities for the perturbed cycle tree

December 24, E.2(i), lines 5428–5431, and Main Theorem 7(i), lines
1023–1027. The common neighborhood contains θ₊, which has ε = 1/100.
All sensitivity thresholds are finite and the tail includes its endpoint.
-/

@[expose] public section

noncomputable section

open Set
open scoped ComplexConjugate

namespace CQL.Cycling.Robust

/-- At the SVE the planar equilibrium has a strictly repelling
neighborhood and is exponentially stable in reversed time. The
conjugate pair belongs to all three actual derivatives. -/
structure SourceInstability (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop where
  equilibrium : IsSVE θ.tree β V
  interior : shares β V ∈ Square
  stationary : θ.field β (shares β V) = 0
  repelling : ∃ ε : ℝ, RepellingLevel (θ.field β) (shares β V) ε
  reverseStable : LocallyExponentiallyStable Square
    (fun γ I => IsIntegralCurveOn γ (fun _ => -(θ.field β)) I) (shares β V)
  spectrum : ∃ w : ℂ, 3 < w.re ∧ 0 < w.im ∧
    complexCharacteristicRoots (fderiv ℝ (θ.field β) (shares β V)).toLinearMap =
      {w, conj w} ∧
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift θ.tree β) V).toLinearMap =
      {w, conj w} + {-1} ∧
    complexCharacteristicRoots
      (fderiv ℝ (relativeJointDrift θ.tree β (V, propensity θ.tree β V)) 0).toLinearMap =
      {w, conj w} + Multiset.replicate 3 (-1)

namespace SourceInstability

variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes} (h : SourceInstability θ β V)

include h

theorem planar_source :
    ∀ z ∈ complexCharacteristicRoots (fderiv ℝ (θ.field β) (shares β V)).toLinearMap,
      0 < z.re ∧ z.im ≠ 0 := by
  obtain ⟨w, hw, hi, he, _⟩ := h.spectrum
  rw [he]
  intro z hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨by linarith, hi.ne'⟩
  · rw [Complex.conj_re, Complex.conj_im]
    exact ⟨by linarith, neg_ne_zero.mpr hi.ne'⟩

/-- Line 580's positive-real-part criterion for the normalized drift,
simultaneously with the corresponding criterion on the relative joint chart. -/
theorem both_unstable :
    ∃ z : ℂ, 0 < z.re ∧
      z ∈ complexCharacteristicRoots (fderiv ℝ (normalizedDrift θ.tree β) V).toLinearMap ∧
      z ∈ complexCharacteristicRoots
        (fderiv ℝ (relativeJointDrift θ.tree β (V, propensity θ.tree β V)) 0).toLinearMap := by
  obtain ⟨w, hw, _, _, hn, hj⟩ := h.spectrum
  rw [hn, hj]
  have hm : w ∈ ({w, conj w} : Multiset ℂ) := by simp [Multiset.insert_eq_cons]
  exact ⟨w, by linarith, Multiset.mem_add.mpr (Or.inl hm), Multiset.mem_add.mpr (Or.inl hm)⟩

theorem joint_counts :
    let roots := complexCharacteristicRoots
      (fderiv ℝ (relativeJointDrift θ.tree β (V, propensity θ.tree β V)) 0).toLinearMap
    HyperbolicSpectrum roots ∧ unstableRootCount roots = 2 ∧
      roots.filter (fun z => z.re < 0) = Multiset.replicate 3 (-1) := by
  obtain ⟨w, hw, _, _, _, hj⟩ := h.spectrum
  have hp : 0 < w.re := by linarith
  rw [hj]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | hn
    · exact hp.ne'
    · simpa only [Complex.conj_re] using hp.ne'
    · rw [Multiset.eq_of_mem_replicate hn]
      norm_num
  · norm_num [unstableRootCount, Multiset.filter_add, Multiset.insert_eq_cons, hp,
      Multiset.replicate_succ]
  · norm_num [Multiset.filter_add, Multiset.insert_eq_cons, hp.not_gt, Multiset.replicate_succ]

end SourceInstability

theorem Θ.source_instability (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
    (hV : IsSVE θ.tree β V) (hβ : (40 : ℝ) ≤ β) (h : FocusBounds (θ.focusMatrix (shares β V))) :
    SourceInstability θ β V := by
  have hp := θ.zero_of_sve hV
  obtain ⟨ε, hε⟩ := θ.repelling_level hp h hβ
  obtain ⟨hre, him⟩ := h.root_parts hβ
  have hr := θ.field_roots hp h
  exact ⟨hV, shares_mem β V, hp, ⟨ε, hε⟩,
    hε.reverse_exponentiallyStable (θ.analyticOnNhd_field β), _,
    hre, him, hr, by rw [θ.normalized_roots hV, hr], by rw [θ.joint_roots hV, hr]⟩

/-- E.2(i). Uniform uniqueness, a nonlinear planar source, and full
visit-count linear instability hold on one open set with a common tail. -/
theorem uniform_source_instability :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V → SourceInstability θ β V := by
  obtain ⟨U, hU, hplus, b, hb, hall⟩ := uniform_focus_bounds
  refine ⟨U, hU, hplus, b, hb, ?_⟩
  intro θ hθ β hβ
  obtain ⟨hu, ht, hB⟩ := hall θ hθ β hβ
  exact ⟨hu, fun V hV => θ.source_instability hV ht (hB _ (θ.zero_of_sve hV))⟩

/-- Main Theorem 7(i), with the specified ε = 1/100 and the full
relative parameter space on AB, BC, C. -/
theorem uniform_both_instabilities :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V → ∃ z : ℂ, 0 < z.re ∧
          z ∈ complexCharacteristicRoots (fderiv ℝ (normalizedDrift θ.tree β) V).toLinearMap ∧
          z ∈ complexCharacteristicRoots
            (fderiv ℝ (relativeJointDrift θ.tree β (V, propensity θ.tree β V)) 0).toLinearMap := by
  obtain ⟨U, hU, hplus, b, hb, hall⟩ := uniform_source_instability
  refine ⟨U, hU, hplus, b, hb, ?_⟩
  intro θ hθ β hβ
  obtain ⟨hu, hi⟩ := hall θ hθ β hβ
  exact ⟨hu, fun V hV => (hi V hV).both_unstable⟩

end CQL.Cycling.Robust
