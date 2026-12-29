module

public import CQL.Examples.RobustEscapeDrift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear projections of a single sufficient-statistic observation

December 24, A.10, lines 2553–2583, specialized to the E.2 family.
The reward r is a signed real observation. The actual incidence means
are used only for the two within-menu differences. All centering uses
the current valuation V, which can differ from the equilibrium valuation.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace CQL.Cycling.Robust

theorem norm_escapeOutcome (i : Classes) (r : ℝ) :
    ‖escapeOutcome i r‖ = max 1 |r| := by
  simp [escapeOutcome, Prod.norm_def, Pi.norm_single, norm_smul]

theorem continuous_escapeOutcome (i : Classes) : Continuous (escapeOutcome i) :=
  continuous_const.prodMk (continuous_id.smul continuous_const)

theorem escapeOutcome_sub (i : Classes) (r s : ℝ) :
    escapeOutcome i r - escapeOutcome i s =
      (r-s) • ((0, Pi.single i 1) : State) := by
  simp [escapeOutcome, sub_smul]

/-- Real scalar component in the direction d. Product norms remain sup norms. -/
def escapeDot (d : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ := d.1 • qProj + d.2 • rProj

theorem escapeDot_apply (d x : ℝ × ℝ) : escapeDot d x = d.1*x.1 + d.2*x.2 := rfl

theorem abs_escapeDot_le {d : ℝ × ℝ} (hd : ‖d‖ ≤ 1) (x : ℝ × ℝ) :
    |escapeDot d x| ≤ 2 * ‖x‖ := by
  have ha : |d.1| ≤ 1 := (norm_fst_le d).trans hd
  have hb : |d.2| ≤ 1 := (norm_snd_le d).trans hd
  rw [escapeDot_apply, two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha).trans (norm_fst_le x))
    ((mul_le_of_le_one_left (abs_nonneg _) hb).trans (norm_snd_le x))

namespace Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}

/-- The current logit mean is globally bounded over every valuation
and every sensitivity on the fixed tree. -/
theorem norm_escapeMean_le (β : Sensitivity) (V : Valuation Classes) :
    ‖(propensity θ.tree β V, rewardMass θ.tree β V)‖ ≤
      ‖θ.escapeLift‖ + ‖θ.escapePoint 0‖ := by
  have h := shares_mem β V
  have hs : ‖shares β V‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.1.1, abs_of_pos h.2.1]
    exact max_le h.1.2.le h.2.2.le
  have he := θ.escapePoint_sub (shares β V) 0
  rw [sub_zero] at he
  rw [← θ.escapePoint_shares, sub_eq_iff_eq_add.mp he]
  exact (norm_add_le _ _).trans (add_le_add_left
    ((θ.escapeLift.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)) _)

/-- Both projected innovations, centered before the menu is known. -/
def escapeNoise (β : Sensitivity) (p : ℝ × ℝ) (V : Valuation Classes) (i : Classes) (r : ℝ) :
    ℝ × ℝ :=
  θ.escapeMap β p (escapeOutcome i r - (propensity θ.tree β V, rewardMass θ.tree β V))

theorem continuous_escapeNoise (β : Sensitivity) (p : ℝ × ℝ) (i : Classes) :
    Continuous (fun x : Valuation Classes × ℝ => θ.escapeNoise β p x.1 i x.2) := by
  have hp : Continuous θ.escapePoint := continuous_iff_continuousAt.mpr fun p =>
    (θ.hasFDerivAt_escapePoint p).continuousAt
  have hs : Continuous (fun x : Valuation Classes × ℝ => shares β x.1) := by
    unfold shares
    fun_prop
  simp only [escapeNoise, ← θ.escapePoint_shares]
  exact (θ.escapeMap β p).continuous.comp
    (((continuous_escapeOutcome i).comp continuous_snd).sub (hp.comp hs))

/-- The reward coefficient is independent of the current valuation. -/
theorem escapeNoise_sub (β : Sensitivity) (p : ℝ × ℝ) (V : Valuation Classes)
    (i : Classes) (r s : ℝ) :
    θ.escapeNoise β p V i r - θ.escapeNoise β p V i s =
      (r-s) • θ.escapeMap β p (0, Pi.single i 1) := by
  rw [escapeNoise, escapeNoise, ← map_sub, sub_sub_sub_cancel_right,
    escapeOutcome_sub, map_smul]

/-- The projected increment is exact, with no Taylor remainder in
the noise. This identity holds for any scalar gain. -/
theorem escapeMap_update (β : Sensitivity) (p : ℝ × ℝ)
    (z : State) (i : Classes) (r a : ℝ) :
    θ.escapeMap β p (z + a • (escapeOutcome i r - z) - θ.escapePoint p) =
      θ.escapeMap β p (z - θ.escapePoint p) +
        a • (θ.escapeMap β p (sufficientDrift θ.tree β z) +
          θ.escapeNoise β p (z.2 / z.1) i r) := by
  rw [escapeNoise, ← map_add, ← map_smul, ← map_add]
  have he : sufficientDrift θ.tree β z =
      (propensity θ.tree β (z.2 / z.1), rewardMass θ.tree β (z.2 / z.1)) - z := rfl
  rw [he, add_comm (_ - z), sub_add_sub_cancel, add_sub_right_comm]

/-- Explicit growth in the realized reward, uniform in V and the
selected class. No bound on the support of the reward law is needed. -/
theorem escapeNoise_growth (β : Sensitivity) (p : ℝ × ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Valuation Classes) (i : Classes) (r : ℝ),
      ‖θ.escapeNoise β p V i r‖ ≤ K * (1 + |r|) := by
  let L := ‖θ.escapeLift‖ + ‖θ.escapePoint 0‖
  let P := θ.escapeMap β p
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨(‖P‖ + 1) * (1 + L), by positivity, ?_⟩
  intro V i r
  let m := (propensity θ.tree β V, rewardMass θ.tree β V)
  have he : ‖escapeOutcome i r‖ ≤ 1 + |r| := by
    rw [norm_escapeOutcome]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  have hm : ‖m‖ ≤ L := θ.norm_escapeMean_le β V
  calc
    ‖P (escapeOutcome i r - m)‖ ≤ ‖P‖ * ‖escapeOutcome i r - m‖ := P.le_opNorm _
    _ ≤ (‖P‖ + 1) * ((1 + |r|) + L) := mul_le_mul
      (le_add_of_nonneg_right zero_le_one) ((norm_sub_le _ _).trans (add_le_add he hm))
      (norm_nonneg _) (by positivity)
    _ ≤ (‖P‖ + 1) * ((1 + L) * (1 + |r|)) :=
      mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hL (abs_nonneg r)]) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- A scalar innovation, including the two coordinate projections and
every possible direction of a radial test. -/
def escapeScalar (β : Sensitivity) (p d : ℝ × ℝ) (V : Valuation Classes)
    (i : Classes) (r : ℝ) : ℝ :=
  escapeDot d (θ.escapeNoise β p V i r)

theorem escapeScalar_fst (β : Sensitivity) (p : ℝ × ℝ) (V : Valuation Classes)
    (i : Classes) (r : ℝ) :
    θ.escapeScalar β p (1,0) V i r = (θ.escapeNoise β p V i r).1 := by
  simp [escapeScalar, escapeDot_apply]

theorem escapeScalar_snd (β : Sensitivity) (p : ℝ × ℝ) (V : Valuation Classes)
    (i : Classes) (r : ℝ) :
    θ.escapeScalar β p (0,1) V i r = (θ.escapeNoise β p V i r).2 := by
  simp [escapeScalar, escapeDot_apply]

theorem continuous_escapeScalar (β : Sensitivity) (p d : ℝ × ℝ) (i : Classes) :
    Continuous (fun x : Valuation Classes × ℝ => θ.escapeScalar β p d x.1 i x.2) :=
  (escapeDot d).continuous.comp (θ.continuous_escapeNoise β p i)

theorem escapeScalar_affine (β : Sensitivity) (p d : ℝ × ℝ) (V : Valuation Classes)
    (i : Classes) (r s : ℝ) :
    θ.escapeScalar β p d V i r = θ.escapeScalar β p d V i s +
      (r-s) * escapeDot d (θ.escapeMap β p (0, Pi.single i 1)) := by
  rw [add_comm, ← sub_eq_iff_eq_add, escapeScalar, escapeScalar, ← map_sub,
    θ.escapeNoise_sub, map_smul, smul_eq_mul]

/-- One constant works for both axes and every direction of sup norm
at most one. Above the indicated cutoff, only the primitive reward tail
is needed to control the squared scalar innovation. -/
theorem escapeScalar_bounds (β : Sensitivity) (p : ℝ × ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ × ℝ, ‖d‖ ≤ 1 →
      ∀ (V : Valuation Classes) (i : Classes) (r : ℝ),
        let X := θ.escapeScalar β p d V i r
        |X| ≤ K * (1 + |r|) ∧ X^2 ≤ 2*K^2 * (1 + r^2) ∧
        ∀ b : ℝ, 1 ≤ b →
          (if K * (1+b) < |X| then X^2 else 0) ≤
            4*K^2 * (if b < |r| then r^2 else 0) := by
  obtain ⟨C,hC,h⟩ := θ.escapeNoise_growth β p
  let K := 2*C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro d hd V i r X
  have hx : |X| ≤ K * (1 + |r|) := by
    rw [show K = 2*C from rfl, mul_assoc]
    exact (abs_escapeDot_le hd _).trans (mul_le_mul_of_nonneg_left (h V i r) (by norm_num))
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
  rw [sq_abs, mul_pow] at hsq
  have h2 : (1 + |r|)^2 ≤ 2 * (1 + r^2) := by
    linarith only [sq_nonneg (1 - |r|), sq_abs r]
  refine ⟨hx, hsq.trans ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg K)]
  intro b hb
  split
  next hlarge =>
    have hr : b < |r| := by
      by_contra! hsmall
      exact hlarge.not_ge (hx.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right hsmall _) hK.le))
    rw [ite_eq_left hr]
    have he : (1 + |r|)^2 ≤ 4 * r^2 := by
      have he' : (1 + |r|)^2 ≤ (2*|r|)^2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hb, hr])
      simpa only [mul_pow, sq_abs, show (2:ℝ)^2 = 4 by norm_num] using he'
    linarith only [hsq, mul_le_mul_of_nonneg_left he (sq_nonneg K)]
  next => split <;> positivity

end Θ

namespace EscapeBounds

variable {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ} (h : EscapeBounds θ β p)

include h

/-- The first coordinate separates the two actual AB incidence means
even after subtracting an arbitrary current state. -/
theorem raw_AB (z : State) :
    (θ.escapeMap β p (escapeOutcome 0 θ.u - z)).1 -
      (θ.escapeMap β p (escapeOutcome 1 θ.v - z)).1 = 1/θ.a := by
  have he : θ.escapeMap β p (escapeOutcome 0 θ.u - z) -
      θ.escapeMap β p (escapeOutcome 1 θ.v - z) = (1/θ.a, 0) := by
    rw [← map_sub, sub_sub_sub_cancel_right]
    change escapeAxes (θ.escapeProjection β p (escapeOutcome 0 θ.u - escapeOutcome 1 θ.v)) = _
    rw [h.projected_AB, escapeAxes_apply]
    simp
  exact congrArg Prod.fst he

theorem raw_AB_abs (z : State) :
    1/θ.a ≤ |(θ.escapeMap β p (escapeOutcome 0 θ.u - z)).1| +
      |(θ.escapeMap β p (escapeOutcome 1 θ.v - z)).1| := by
  rw [← h.raw_AB z]
  exact (le_abs_self _).trans (abs_sub _ _)

/-- Local positive excitation in the first component from the two AB
incidences alone. The absolute values are taken at each reward mean,
after subtracting the current sufficient state. -/
theorem raw_AB_local :
    ∃ σ : ℝ, 0 < σ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : State, ‖z - θ.escapePoint p‖ < δ →
        σ ≤ θ.a * logit β (z.2/z.1) ab 0 * |(θ.escapeMap β p (escapeOutcome 0 θ.u - z)).1| +
          θ.a * logit β (z.2/z.1) ab 1 * |(θ.escapeMap β p (escapeOutcome 1 θ.v - z)).1| := by
  have hp := θ.mem_of_field_zero h.stationary
  let σ := min p.1 (1-p.1) / 2
  have hσ : 0 < σ := half_pos (lt_min hp.1.1 (sub_pos.mpr hp.1.2))
  have ht : Tendsto (escapeShares β) (𝓝 (θ.escapePoint p)) (𝓝 p) := by
    have hc := (analyticAt_escapeShares β h.root.1.1.1).continuousAt.tendsto
    rwa [θ.escapeShares_eq h.stationary] at hc
  have hq : σ < p.1 := (half_lt_self (lt_min hp.1.1
    (sub_pos.mpr hp.1.2))).trans_le (min_le_left _ _)
  have hr : σ < 1-p.1 := (half_lt_self (lt_min hp.1.1
    (sub_pos.mpr hp.1.2))).trans_le (min_le_right _ _)
  have hs := ht.fst_nhds.eventually_const_lt hq
  have hu := (ht.fst_nhds.const_sub 1).eventually_const_lt hr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hu)
  refine ⟨σ, hσ, δ, hδ, ?_⟩
  intro z hz
  have hm := hball (show z ∈ Metric.ball (θ.escapePoint p) δ by
    rwa [Metric.mem_ball, dist_eq_norm])
  rw [(logit_rows β (z.2/z.1)).1]
  calc
    σ = (θ.a * σ) * (1/θ.a) := by
      rw [mul_comm θ.a, mul_assoc, mul_div_cancel₀ _ θ.a_pos.ne', mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h.raw_AB_abs z) (mul_pos θ.a_pos hσ).le).trans (by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.1.le θ.a_pos.le) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2.le θ.a_pos.le) (abs_nonneg _)))

theorem noise_AB (V : Valuation Classes) :
    θ.escapeNoise β p V 0 (payoff0 θ.tree ab 0) -
        θ.escapeNoise β p V 1 (payoff0 θ.tree ab 1) = (1/θ.a, 0) := by
  rw [Θ.escapeNoise, Θ.escapeNoise, ← map_sub, sub_sub_sub_cancel_right, θ.payoff_table.1]
  change escapeAxes (θ.escapeProjection β p (escapeOutcome 0 θ.u - escapeOutcome 1 θ.v)) = _
  rw [h.projected_AB, escapeAxes_apply]
  simp

theorem noise_BC (V : Valuation Classes) :
    θ.escapeNoise β p V 2 (payoff0 θ.tree bc 2) -
        θ.escapeNoise β p V 1 (payoff0 θ.tree bc 1) =
      (-(1/θ.b)/2, (Real.sqrt 3 / 2) * (1/θ.b)) := by
  rw [Θ.escapeNoise, Θ.escapeNoise, ← map_sub, sub_sub_sub_cancel_right, θ.payoff_table.2.1]
  change escapeAxes (θ.escapeProjection β p (escapeOutcome 2 θ.z - escapeOutcome 1 θ.w)) = _
  rw [h.projected_BC, escapeAxes_apply]
  simp [neg_div]

end EscapeBounds

end CQL.Cycling.Robust
