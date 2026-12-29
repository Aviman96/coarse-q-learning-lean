module

public import CQL.Quotient.LinearSource
public import CQL.Math.CompactPathLimits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear escape from a planar source

December 24, E.5, p. 102, lines 5757–5765. Differentiability at the
equilibrium suffices for the estimate. On the chosen sublevel all
forward trajectories expand in the quadratic form, at a rate allowed
to depend on the source. A trajectory cannot re-enter this sublevel.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.PlanarSource

namespace Form

open CQL.Escape

variable {A : Plane →L[ℝ] Plane} (P : Form A) {F : Plane → Plane} {p : Plane}

def rate : ℝ := P.t * P.d / (2 * P.size)

theorem rate_pos : 0 < P.rate :=
  div_pos (mul_pos P.trace_pos P.det_pos) (mul_pos zero_lt_two P.size_pos)

private theorem energy_deriv {γ : ℝ → Plane} {w : Plane} {t : ℝ} {I : Set ℝ}
    (h : HasDerivWithinAt γ w I t) :
    HasDerivWithinAt (fun s => energy (γ s)) (2 * pairing (γ t) w) I t := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  apply ((h₁.pow 2).add (h₂.pow 2)).congr_deriv
  dsimp [pairing]
  ring

theorem value_deriv {γ : ℝ → Plane} {w : Plane} {t : ℝ} {I : Set ℝ}
    (h : HasDerivWithinAt γ w I t) :
    HasDerivWithinAt (fun s => P.value (γ s)) (P.slope (γ t) w) I t := by
  apply (((energy_deriv h).const_mul P.d).add
    (energy_deriv (P.B.hasFDerivAt.comp_hasDerivWithinAt t h))).congr_deriv
  dsimp [slope]
  ring

private theorem scale_le (u : Plane) :
    P.rate * P.value u ≤ P.t * P.d * ‖u‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (P.upper u) P.rate_pos.le).trans_eq ?_
  unfold rate
  field_simp [P.size_pos.ne']

private theorem error_le (u w : Plane)
    (hw : ‖w‖ ≤ P.t * P.d / (4 * P.size) * ‖u‖) :
    |P.slope u w| ≤ P.t * P.d * ‖u‖ ^ 2 := by
  have hc : 0 < P.size := P.size_pos
  refine (P.slope_error u w).trans ((mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 4 * P.size * ‖u‖ by positivity)).trans_eq ?_)
  field_simp

theorem expands_near (hp : F p = 0) (hd : HasFDerivAt F A p) :
    ∀ᶠ q in 𝓝 p, P.rate * P.value (q-p) ≤ P.slope (q-p) (F q) := by
  have hc : 0 < P.t * P.d / (4 * P.size) :=
    div_pos (mul_pos P.trace_pos P.det_pos) (mul_pos (by norm_num) P.size_pos)
  filter_upwards [hd.isLittleO.bound hc] with q hq
  rw [hp, sub_zero] at hq
  have h := (neg_le_abs _).trans (P.error_le _ _ hq)
  rw [P.slope_sub, P.slope_linear] at h
  have hle := mul_le_mul_of_nonneg_left (norm_sq_le_energy (q-p))
    (mul_pos P.trace_pos P.det_pos).le
  linarith only [h, hle, P.scale_le (q-p)]

end Form

/-- A fixed positive sublevel on which the full nonlinear derivative
of the energy controls the energy itself. -/
structure Repeller (F : Plane → Plane) (p : Plane) where
  P : Form (fderiv ℝ F p)
  ε : ℝ
  pos : 0 < ε
  expands : ∀ q, P.value (q-p) ≤ ε → P.rate * P.value (q-p) ≤ P.slope (q-p) (F q)

variable {F : Plane → Plane} {p : Plane}

theorem repeller_of_source (hp : F p = 0) (hd : DifferentiableAt ℝ F p)
    (hs : ∀ z ∈ complexCharacteristicRoots (fderiv ℝ F p).toLinearMap, 0 < z.re) :
    Nonempty (Repeller F p) := by
  obtain ⟨P⟩ := form_of_source hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (P.expands_near hp hd.hasFDerivAt)
  refine ⟨P, P.d * (r/2)^2, mul_pos P.det_pos (sq_pos_of_pos (half_pos hr)), ?_⟩
  intro q hq
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  exact ((sq_le_sq₀ (norm_nonneg _) (half_pos hr).le).mp
    (le_of_mul_le_mul_left ((P.lower _).trans hq) P.det_pos)).trans_lt (half_lt_self hr)

namespace Repeller

variable (R : Repeller F p) {γ : ℝ → Plane} {s t : ℝ}

theorem neighborhood : {q | R.P.value (q-p) < R.ε} ∈ 𝓝 p := by
  apply (isOpen_lt (R.P.continuous_value.comp (continuous_id.sub continuous_const))
    continuous_const).mem_nhds
  simpa using R.pos

theorem growth (hst : s ≤ t) (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc s t))
    (hstay : ∀ x ∈ Ioo s t, R.P.value (γ x-p) ≤ R.ε) :
    Real.exp (R.P.rate * (t-s)) * R.P.value (γ s-p) ≤ R.P.value (γ t-p) := by
  let G (x : ℝ) := Real.exp (R.P.rate * (t-x)) * R.P.value (γ x-p)
  let dG (x : ℝ) := Real.exp (R.P.rate * (t-x)) *
    (R.P.slope (γ x-p) (F (γ x)) - R.P.rate * R.P.value (γ x-p))
  have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivWithinAt G (dG x) (Icc s t) x := by
    have hex := (((hasDerivAt_id x).const_sub t).const_mul R.P.rate).exp
    apply (hex.hasDerivWithinAt.mul
      (R.P.value_deriv ((hγ x hx).sub_const p))).congr_deriv
    dsimp [dG]
    ring
  have hmono : MonotoneOn G (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (R.expands _ (hstay x hx)))
  simpa [G] using hmono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

/-- A last visit to the closed complement before a terminal point
in the open sublevel would contradict the growth estimate. -/
theorem backward_bound (hst : s ≤ t) (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc s t))
    (ht : R.P.value (γ t-p) < R.ε) :
    Real.exp (R.P.rate * (t-s)) * R.P.value (γ s-p) ≤ R.P.value (γ t-p) := by
  apply R.growth hst hγ
  intro x hx
  by_contra! hbad
  let K := {y ∈ Icc s t | R.ε ≤ R.P.value (γ y-p)}
  have hc : ContinuousOn (fun y => R.P.value (γ y-p)) (Icc s t) :=
    R.P.continuous_value.comp_continuousOn (hγ.continuousOn.sub continuousOn_const)
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ hy => hy.1)
  obtain ⟨u, hu, hmax⟩ := hK.exists_isGreatest ⟨x, Ioo_subset_Icc_self hx, hbad.le⟩
  have hus : Icc u t ⊆ Icc s t := Icc_subset_Icc_left hu.1.1
  have hstay (y : ℝ) (hy : y ∈ Ioo u t) : R.P.value (γ y-p) ≤ R.ε := by
    by_contra! he
    exact hy.1.not_ge (hmax ⟨hus (Ioo_subset_Icc_self hy), he.le⟩)
  have hg := R.growth hu.1.2 (hγ.mono hus) hstay
  have hex : 1 ≤ Real.exp (R.P.rate * (t-u)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg R.P.rate_pos.le (sub_nonneg.mpr hu.1.2))
  exact ht.not_ge ((le_mul_of_one_le_left R.pos.le hex).trans
    ((mul_le_mul_of_nonneg_left hu.2 (Real.exp_pos _).le).trans hg))

theorem eventual_exit (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0)) (hne : γ 0 ≠ p) :
    ∀ᶠ t in atTop, R.ε ≤ R.P.value (γ t-p) := by
  have he := R.P.value_pos (sub_ne_zero.mpr hne)
  have ht : Tendsto (fun t => Real.exp (R.P.rate * t) * R.P.value (γ 0-p)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop R.P.rate_pos)).atTop_mul_const he
  filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually (eventually_ge_atTop R.ε)]
    with t ht hlarge
  by_contra! hlt
  have hg := R.backward_bound ht (hγ.mono Icc_subset_Ici_self) hlt
  rw [sub_zero] at hg
  exact hlt.not_ge (hlarge.trans hg)

include R in
theorem not_mem_limits (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0)) (hne : γ 0 ≠ p) :
    p ∉ realTimeLimits γ := by
  rintro ⟨t,ht,hp⟩
  obtain ⟨n,h₁,h₂⟩ := ((ht.eventually (R.eventual_exit hγ hne)).and
    (hp.eventually R.neighborhood)).exists
  exact h₂.not_ge h₁

end Repeller
end CQL.PlanarSource
