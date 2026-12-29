module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# A continuous logarithm of secants between two consecutive arcs

For the deterministic planar argument in E.5, December 24, p. 102.
A continuous velocity gives a continuous average on every time chord,
also at a zero time difference. Nonvanishing follows from injectivity
except at the common endpoint, where transversality suffices.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped unitInterval Topology

namespace CQL.PlanarLimit

private theorem global_log {f : (ℝ × ℝ) → ℂ}
    (hc : Continuous f) (hn : ∀ z, f z ≠ 0) :
    ∃ L : (ℝ × ℝ) → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = f z := by
  let H : C(I × (ℝ × ℝ), {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨f (x.1.val • x.2), hn _⟩,
      (hc.comp (show Continuous (fun x : I × (ℝ × ℝ) => x.1.val • x.2) by
        fun_prop)).subtype_mk _⟩
  let G : C(ℝ × ℝ, ℂ) := ⟨fun _ => Complex.log (f 0), continuous_const⟩
  let p := fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})
  have h₀ : ∀ x, H (0,x) = p (G x) := by
    intro x
    apply Subtype.ext
    change f ((0 : I).val • x) = Complex.exp (Complex.log (f 0))
    simp [Complex.exp_log (hn _)]
  let L := Complex.isCoveringMap_exp.liftHomotopy H G h₀
  have hL : p ∘ L = H := Complex.isCoveringMap_exp.liftHomotopy_lifts H G h₀
  refine ⟨fun x => L (1,x), by fun_prop, fun x => ?_⟩
  have he := congrArg Subtype.val (congrFun hL (1,x))
  change Complex.exp (L (1,x)) = f ((1 : I).val • x) at he
  simpa using he

private def chord (v : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∫ r in (0 : ℝ)..1, v (z.1 + (z.2 - z.1) * r)

private theorem continuous_chord {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous (chord v) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : ℝ × ℝ) (r : ℝ) => v (z.1 + (z.2 - z.1) * r))
  unfold Function.uncurry
  fun_prop

private theorem chord_eq {v γ : ℝ → ℂ} {a b : ℝ} (hv : Continuous v) (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt γ (v x) x) :
    chord v (a,b) = (b-a)⁻¹ • (γ b - γ a) := by
  change (∫ r in (0 : ℝ)..1, v (a + (b-a) * r)) = _
  rw [intervalIntegral.integral_comp_add_mul v (sub_ne_zero.mpr hab.ne'), mul_zero,
    mul_one, add_zero, show a + (b-a) = b by abel, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by rwa [uIcc_of_le hab.le] at hx)) (hv.intervalIntegrable _ _)]

/-- A logarithm of the normalized chords, on a whole rectangle including
the common endpoint. The logarithm is extended continuously to the
ambient plane only for convenience at the four edges. -/
theorem secant_log {γ v : ℝ → ℂ} {s t u : ℝ}
    (hst : s < t) (htu : t < u) (hv : Continuous v)
    (hd : ∀ x ∈ Icc s u, HasDerivAt γ (v x) x)
    (hi : InjOn γ (Icc s u)) (hne : v t ≠ 0) :
    ∃ L : (ℝ × ℝ) → ℂ, Continuous L ∧ Complex.exp (L (t,t)) = v t ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc t u, a < b →
        Complex.exp (L (a,b)) = (b-a)⁻¹ • (γ b - γ a) := by
  let r (z : ℝ × ℝ) := (max s (min t z.1), max t (min u z.2))
  have hr : Continuous r := by unfold r; fun_prop
  have hm (z : ℝ × ℝ) : (r z).1 ∈ Icc s t ∧ (r z).2 ∈ Icc t u :=
    ⟨⟨le_max_left _ _, max_le hst.le (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le htu.le (min_le_left _ _)⟩⟩
  have he {a b} (ha : a ∈ Icc s t) (hb : b ∈ Icc t u) : r (a,b) = (a,b) := by
    simp [r, min_eq_right ha.2, max_eq_right ha.1, min_eq_right hb.2, max_eq_right hb.1]
  have hch {a b} (ha : a ∈ Icc s t) (hb : b ∈ Icc t u) (hab : a < b) :
      chord v (a,b) = (b-a)⁻¹ • (γ b - γ a) :=
    chord_eq hv hab (fun x hx => hd x (Icc_subset_Icc ha.1 hb.2 hx))
  have hn (z : ℝ × ℝ) : (chord v ∘ r) z ≠ 0 := by
    obtain ⟨ha,hb⟩ := hm z
    rcases (ha.2.trans hb.1).eq_or_lt with h | h
    · have h₁ := le_antisymm ha.2 (hb.1.trans_eq h.symm)
      have h₂ := h.symm.trans h₁
      simpa [chord,h₁,h₂] using hne
    · change chord v ((r z).1, (r z).2) ≠ 0
      rw [hch ha hb h]
      refine smul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h.ne')) (sub_ne_zero.mpr ?_)
      exact fun heq => h.ne' (hi ⟨hst.le.trans hb.1,hb.2⟩ ⟨ha.1,ha.2.trans htu.le⟩ heq)
  obtain ⟨L,hL,hlog⟩ := global_log ((continuous_chord hv).comp hr) hn
  refine ⟨L,hL,?_,?_⟩
  · rw [hlog, Function.comp_apply, he (right_mem_Icc.mpr hst.le) (left_mem_Icc.mpr htu.le)]
    simp [chord]
  · intro a ha b hb hab
    rw [hlog, Function.comp_apply, he ha hb, hch ha hb hab]

/-- On a connected branch away from the closed negative real ray,
the imaginary part of any continuous logarithm differs from the
principal argument by a fixed constant. An endpoint limit from the
lower half-plane therefore lies below every upper half-plane value. -/
theorem angle_increase {f : ℝ → ℂ} (hc : Continuous f) {a b : ℝ} {S : Set ℝ}
    (hS : IsPreconnected S) (hb : b ∈ S)
    (hslit : ∀ x ∈ S, Complex.exp (f x) ∈ Complex.slitPlane)
    (hp : 0 < (Complex.exp (f b)).im) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 a) (hn : ∀ᶠ x in l, x ∈ S ∧ (Complex.exp (f x)).im < 0) :
    (f a).im < (f b).im := by
  let d (x : ℝ) := f x - Complex.log (Complex.exp (f x))
  have hd : ContinuousOn d S :=
    hc.continuousOn.sub ((Complex.continuous_exp.comp hc).continuousOn.clog hslit)
  have same {x : ℝ} (hx : x ∈ S) : d x = d b := by
    apply Complex.isCoveringMap_exp.constOn_of_comp hS hd _ hx hb
    intro u _ v _
    apply Subtype.ext
    change Complex.exp (d u) = Complex.exp (d v)
    simp [d, Complex.exp_sub, Complex.exp_log, Complex.exp_ne_zero]
  have hle : (f a).im ≤ (d b).im := by
    apply le_of_tendsto (((Complex.continuous_im.comp hc).tendsto a).mono_left hl)
    filter_upwards [hn] with x hx
    rw [← same hx.1]
    change (f x).im ≤ (f x - Complex.log (Complex.exp (f x))).im
    rw [Complex.sub_im, Complex.log_im]
    linarith only [Complex.arg_neg_iff.mpr hx.2]
  have he : 0 < (Complex.exp (f b)).arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le)
      (fun h => hp.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  exact hle.trans_lt (by simpa [d, Complex.log_im] using sub_lt_self (f b).im he)

end CQL.PlanarLimit
