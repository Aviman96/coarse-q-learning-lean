module

public import CQL.Saddle.PlaneTests
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Differentiating the zero curve twice

A smooth zero curve with horizontal tangent and nonzero height
acceleration gives the two derivative tests as soon as the left
null functional is nonzero on the parameter column.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter Function
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → E} {p : E × ℝ} {a : E} {x : ℝ → E × ℝ} {L : E →L[ℝ] ℝ}

theorem eventual_diff {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {G : A → B} {w : A}
    (h : ContDiffAt ℝ ∞ G w) : ∀ᶠ u in 𝓝 w, DifferentiableAt ℝ G u :=
  ((h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ hu =>
    hu.differentiableAt (by simp)

theorem second_diff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {y : ℝ → A} (h : ContDiffAt ℝ ∞ y 0) : DifferentiableAt ℝ (deriv y) 0 :=
  (h.derivWithin (m := 1) (by simp)).differentiableAt (by simp)

theorem chain_vanishes (hf : ContDiffAt ℝ ∞ F p)
    (hx : ContDiffAt ℝ ∞ x 0) (hp : x 0 = p) (hz : ∀ᶠ t in 𝓝 0, F (x t) = 0) :
    (fun t => fderiv ℝ F (x t) (deriv x t)) =ᶠ[𝓝 0] fun _ => 0 := by
  have he : F ∘ x =ᶠ[𝓝 0] fun _ => 0 := hz
  have hc : Tendsto x (𝓝 0) (𝓝 p) := hp ▸ hx.continuousAt
  filter_upwards [eventual_diff hx,hc.eventually (eventual_diff hf),he.deriv]
    with t ht hu hd
  rw [← (hu.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv,hd,deriv_const]

theorem acceleration (hf : ContDiffAt ℝ ∞ F p)
    (hx : ContDiffAt ℝ ∞ x 0) (hp : x 0 = p) (hz : ∀ᶠ t in 𝓝 0, F (x t) = 0)
    (ha : deriv x 0 = (a,0)) :
    horizontal F p a = 0 ∧
      quadratic F p a + fderiv ℝ F p (deriv (deriv x) 0) = 0 := by
  have he := chain_vanishes hf hx hp hz
  have ht : fderiv ℝ F (x 0) (deriv x 0) = 0 := he.self_of_nhds
  rw [hp,ha] at ht
  refine ⟨ht,?_⟩
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (x 0) := by
    rw [hp]
    exact (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt 0 (hx.differentiableAt (by simp)).hasDerivAt
  have hu := (hc.clm_apply (second_diff hx).hasDerivAt).unique
    ((hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq he)
  simp only [comp_apply,hp,ha] at hu
  exact hu

theorem curve_tests (hf : ContDiffAt ℝ ∞ F p) (hx : ContDiffAt ℝ ∞ x 0)
    (hp : x 0 = p) (hz : ∀ᶠ t in 𝓝 0, F (x t) = 0)
    (ha : deriv x 0 = (a,0)) (hn : a ≠ 0) (hc : (deriv (deriv x) 0).2 ≠ 0)
    (hL : ∀ v, L (fderiv ℝ F p v) = v.2) :
    Tests F p a L ∧ L (quadratic F p a) = -(deriv (deriv x) 0).2 := by
  obtain ⟨hr,he⟩ := acceleration hf hx hp hz ha
  have e := congrArg L he
  rw [map_add,hL,map_zero,← eq_neg_iff_add_eq_zero] at e
  have hu : L (parameter F p) = 1 := hL (0,1)
  have hne : L (parameter F p) ≠ 0 := by rw [hu]; exact one_ne_zero
  have hl : L ≠ 0 := by intro hl; rw [hl] at hne; exact hne rfl
  exact ⟨⟨hr,hn,fun b => hL (b,0),hl,hne,by rw [e]; exact neg_ne_zero.mpr hc⟩,e⟩

end CQL.Saddle
