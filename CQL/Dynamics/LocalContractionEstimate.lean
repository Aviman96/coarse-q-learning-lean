module

public import CQL.Dynamics.ShiftedDerivativeComparison
public import CQL.Core.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay toward a locally contracting assessment

Theorem B.6, Appendix B, lines 1200–1237 (physical PDF p. 62).
A positive diagonal adjustment clock preserves sup-norm contraction toward a
fixed point. Each clock may vary along the trajectory.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

/-- A fixed point of an assessment which contracts on its closed radius-r ball
attracts any valuation path starting in the ball at rate a(1-q), provided its
coordinate gains lie between a positive lower bound a and a finite upper bound b. -/
theorem IsSVE.dist_le_exp_of_localContraction {p : Valuation S} (hp : IsSVE T β p)
    {r : ℝ} (hr : 0 < r) {q : ℝ≥0} (hq : q < 1)
    (hLip : LipschitzOnWith q (assessment T β) (closedBall p r))
    {v gain : ℝ → Valuation S} (h₀ : v 0 ∈ closedBall p r)
    {a b : ℝ} (ha : 0 < a)
    (hrate : ∀ s ≥ 0, ∀ i, a ≤ gain s i ∧ gain s i ≤ b)
    (hv : ∀ s ≥ 0, ∀ i, HasDerivWithinAt (fun t => v t i)
      (gain s i * (assessment T β (v s) i-v s i)) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (v t) p ≤ Real.exp (-(a*(1-(q:ℝ))*t)) * dist (v 0) p := by
  let e (s : ℝ) := v s - p
  let de (s : ℝ) (i : S) := gain s i * (assessment T β (v s) i-v s i)
  let α := a*(1-(q:ℝ))
  have hq' : (q:ℝ) < 1 := hq
  have hα : 0 < α := mul_pos ha (sub_pos.mpr hq')
  have he (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt e (de s) (Ici 0) s :=
    (hasDerivWithinAt_pi.mpr (hv s hs)).sub_const p
  have i₀ : Nonempty S := T.support.nonempty_class
  have hab := (hrate 0 le_rfl (Classical.choice i₀)).1.trans (hrate 0 le_rfl (Classical.choice i₀)).2
  have hgap : 0 ≤ b-α := by dsimp [α]; nlinarith [mul_nonneg ha.le q.coe_nonneg]
  have shifted (s : ℝ) (hs : 0 ≤ s) (hball : v s ∈ closedBall p r) :
      ‖de s + b • e s‖ ≤ (b-α)*‖e s‖ := by
    have hg := hLip.dist_le_mul (v s) hball p (mem_closedBall_self hr.le)
    rw [dist_eq_norm, dist_eq_norm, ← (show p = assessment T β p from hp)] at hg
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hgap (norm_nonneg _))).mpr
    intro i
    have hg₁ := (norm_le_pi_norm (assessment T β (v s)-p) i).trans hg
    have hi := hrate s hs i
    have hn := ha.le.trans hi.1
    have hid : (de s + b • e s) i =
        (b-gain s i)*e s i + gain s i*(assessment T β (v s) i-p i) := by
      dsimp [de,e]
      ring
    rw [Real.norm_eq_abs, hid]
    calc
      _ ≤ |(b-gain s i)*e s i| + |gain s i*(assessment T β (v s) i-p i)| := abs_add_le _ _
      _ ≤ (b-gain s i)*‖e s‖ + gain s i*((q:ℝ)*‖e s‖) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hi.2), abs_of_nonneg hn]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (e s) i) (sub_nonneg.mpr hi.2))
          (mul_le_mul_of_nonneg_left hg₁ hn)
      _ = (b-gain s i*(1-(q:ℝ)))*‖e s‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left
        (mul_le_mul_of_nonneg_right hi.1 (sub_nonneg.mpr hq'.le)) b) (norm_nonneg _)

  let W (s : ℝ) := Real.exp (b*s) • e s
  let dW (s : ℝ) := Real.exp (b*s) • (de s + b • e s)
  have hexp (s : ℝ) : HasDerivAt (fun j : ℝ => Real.exp (b*j)) (Real.exp (b*s)*b) s := by
    simpa using ((hasDerivAt_id s).const_mul b).exp
  have hW (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt W (dW s) (Ici 0) s := by
    simpa [W,dW,smul_add,smul_smul] using (hexp s).hasDerivWithinAt.fun_smul (he s hs)
  have within : ∀ s ∈ Icc 0 t, v s ∈ closedBall p r := by
    have fenced := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (f := W) (f' := dW) (B := fun s : ℝ => Real.exp (b*s)*r)
      (HasDerivWithinAt.continuousOn (fun s hs => (hW s hs.1).mono Icc_subset_Ici_self))
      (fun s hs => (hW s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (by simpa [W,e,dist_eq_norm] using mem_closedBall.mp h₀)
      (fun s => (hexp s).mul_const r) (fun s hs hcontact => ?_)
    · intro s hs
      have h := fenced hs
      simpa only [W, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), e,
        mul_le_mul_iff_right₀ (Real.exp_pos _), mem_closedBall, dist_eq_norm] using h
    · simp only [W, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hcontact
      have hboundary : ‖e s‖ = r := mul_left_cancel₀ (Real.exp_pos _).ne' hcontact
      have hball : v s ∈ closedBall p r := by
        simpa only [mem_closedBall, dist_eq_norm, e] using hboundary.le
      have h := shifted s hs.1 hball
      rw [hboundary] at h
      simp only [dW, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (h.trans_lt (by nlinarith [mul_pos hα hr])) (Real.exp_pos _)
  have h := norm_le_exp_of_shifted_deriv_le (μ := b) (a := α) (B := 0) ht
    (fun s hs => (he s hs.1).mono Icc_subset_Ici_self)
    (fun s hs => by simpa using shifted s hs.1 (within s hs))
  simpa [dist_eq_norm, e, α, neg_mul] using h

end CQL
