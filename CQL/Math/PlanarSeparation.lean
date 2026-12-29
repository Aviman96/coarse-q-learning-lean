module

public import CQL.Math.PlanarPeriod
public import CQL.Math.PlanarLift
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Strict separation of a periodic planar orbit by affine levels

Appendix F.3 (24 December 2026, PDF p. 109, lines 6309–6318) needs the
orbit to attain values on both sides of the equilibrium value of (F.5).
The proof varies the field along the segments joining a point in the
domain to all points of the orbit.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped unitInterval Topology

namespace CQL

variable {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {T : ℝ}

/-- From any point of the convex domain, some segment to a nonconstant
periodic orbit encounters a zero of the field strictly before the orbit.
The chosen starting point is allowed to be a zero. -/
theorem periodic_planar_zero_on_segment (hD : Convex ℝ D)
    (hF : LocallyLipschitzOn D F) (hγ : ∀ t, γ t ∈ D)
    (hsol : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hT : 0 < T) (hper : Function.Periodic γ T) (hne : ∃ t s, γ t ≠ γ s)
    {y : ℝ × ℝ} (hy : y ∈ D) :
    ∃ t s : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ F ((1 - s) • y + s • γ t) = 0 := by
  obtain ⟨hv, P, hP, hp, hs⟩ := periodic_solution_regular hF hγ hsol hT hper hne
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hsol t).continuousAt
  let x (a : I × ℝ) := (1 - a.1.val) • y + a.1.val • γ a.2
  have hm (a) : x a ∈ D := hD hy (hγ a.2) (sub_nonneg.mpr a.1.property.2)
    a.1.property.1 (sub_add_cancel _ _)
  have hx : Continuous x := by unfold x; fun_prop
  have hfp (s : I) : Function.Periodic (fun t => F (x (s, t))) P := by
    intro t
    simp only [x, hp t]
  have h0 (t : ℝ) : F (x (0, t)) = F y := by simp [x]
  have h1 (t : ℝ) : F (x (1, t)) = F (γ t) := by simp [x]
  obtain ⟨⟨s, t⟩, hz⟩ := periodic_planar_homotopy_zero hP hp hs hsol
    (hF.continuousOn.comp_continuous hc hγ) (F ∘ x)
    (hF.continuousOn.comp_continuous hx hm) hfp h0 h1
  refine ⟨t, s.val, ⟨s.property.1, lt_of_le_of_ne s.property.2 ?_⟩, hz⟩
  intro he
  have h : s = 1 := Subtype.ext he
  subst s
  exact hv t ((h1 t).symm.trans hz)

/-- Openness supplies a point strictly above the given level, even when
only one of the two linear coefficients is nonzero. -/
private theorem affine_exists_above (hDo : IsOpen D) {p : ℝ × ℝ} (hp : p ∈ D)
    {H : ℝ × ℝ → ℝ} {k u v : ℝ}
    (hH : ∀ z, H z = k + u * z.1 + v * z.2) (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃ y ∈ D, H p < H y := by
  let f (s : ℝ) := p + s • (u, v)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ D :=
    hc.continuousWithinAt.eventually
      (hDo.eventually_mem (by simpa only [f, zero_smul, add_zero] using hp))
  obtain ⟨s, hs, hpos⟩ := (hm.and self_mem_nhdsWithin).exists
  have hsq : 0 < u ^ 2 + v ^ 2 := by
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  refine ⟨f s, hs, sub_pos.mp ?_⟩
  have he : H (f s) - H p = s * (u ^ 2 + v ^ 2) := by
    rw [hH, hH]
    simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  exact mul_pos hpos hsq

private theorem periodic_planar_affine_below (hDo : IsOpen D) (hD : Convex ℝ D)
    (hF : LocallyLipschitzOn D F) (hγ : ∀ t, γ t ∈ D)
    (hsol : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hT : 0 < T) (hper : Function.Periodic γ T) (hne : ∃ t s, γ t ≠ γ s)
    {p : ℝ × ℝ} (hp : p ∈ D) (hu : ∀ z ∈ D, F z = 0 → z = p)
    {H : ℝ × ℝ → ℝ} {k u v : ℝ}
    (hH : ∀ z, H z = k + u * z.1 + v * z.2) (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃ t, H (γ t) < H p := by
  obtain ⟨y, hy, hpy⟩ := affine_exists_above hDo hp hH hn
  obtain ⟨t, s, hs, hz⟩ := periodic_planar_zero_on_segment hD hF hγ hsol hT hper hne hy
  have he := hu _ (hD hy (hγ t) (sub_nonneg.mpr hs.2.le) hs.1 (sub_add_cancel _ _)) hz
  have hcomb : H p = (1 - s) * H y + s * H (γ t) := by
    rw [← he, hH, hH, hH]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨t, lt_of_not_ge ?_⟩
  intro hge
  linarith only [hcomb, mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hpy),
    mul_nonneg hs.1 (sub_nonneg.mpr hge)]

/-- A nonconstant affine scalar on an open convex plane domain attains
values strictly below and above its value at the unique equilibrium along
any nonconstant periodic solution. The period is arbitrary and positive. -/
theorem periodic_planar_affine_straddle (hDo : IsOpen D) (hD : Convex ℝ D)
    (hF : LocallyLipschitzOn D F) (hγ : ∀ t, γ t ∈ D)
    (hsol : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hT : 0 < T) (hper : Function.Periodic γ T) (hne : ∃ t s, γ t ≠ γ s)
    {p : ℝ × ℝ} (hp : p ∈ D) (hu : ∀ z ∈ D, F z = 0 → z = p)
    {H : ℝ × ℝ → ℝ} {k u v : ℝ}
    (hH : ∀ z, H z = k + u * z.1 + v * z.2) (hn : u ≠ 0 ∨ v ≠ 0) :
    (∃ t, H (γ t) < H p) ∧ (∃ t, H p < H (γ t)) := by
  refine ⟨periodic_planar_affine_below hDo hD hF hγ hsol hT hper hne hp hu hH hn, ?_⟩
  obtain ⟨t, ht⟩ := periodic_planar_affine_below hDo hD hF hγ hsol hT hper hne hp hu
    (H := fun z => -H z) (k := -k) (u := -u) (v := -v)
    (fun z => by rw [hH]; ring) (by simpa using hn)
  exact ⟨t, neg_lt_neg_iff.mp ht⟩

end CQL
