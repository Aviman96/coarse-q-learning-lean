module

public import CQL.Dynamics.CompetitivePotential

/-!
# Logit directions and variance on a supported menu

Each row sums to one. The derivative of the row sums to zero,
so subtracting a menu-dependent constant has no effect on a pairing.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
variable (β : Sensitivity) (v : Valuation S)

def policy : RawProfile T.support := (logitProfile T.support β v).val

theorem policy_pos : Positive (policy T β v) :=
  fun ω i => (logit_pos_iff β v ω.val i).mpr

theorem policy_cont (ω : Menu T.support) (i : S) :
    Continuous (fun w => policy T β w ω i) :=
  continuous_iff_continuousAt.mpr fun w => (hasFDerivAt_logit β w ω.val i).continuousAt

theorem policy_sum (ω : Menu T.support) : ∑ i ∈ ω.val, policy T β v ω i = 1 :=
  sum_logit β v (T.support.menu_ne _ ω.property)

theorem log_policy (ω : Menu T.support) {i : S} (hi : i ∈ ω.val) :
    Real.log (policy T β v ω i) = (β : ℝ) * v i - Real.log (logitDenom β v ω.val) := by
  change Real.log (logit β v ω.val i) = _
  rw [logit_of_mem _ _ hi,Real.log_div (Real.exp_pos _).ne'
    (denom_pos β v (T.support.menu_ne _ ω.property)).ne',Real.log_exp]

theorem total_policy (i : S) : total T (policy T β v) i = propensity T β v i := rfl

theorem marginal_policy {b : S → ℝ} (hb : Benchmark T b) (i : S) :
    marginal T b (policy T β v) i = assessment T β v i :=
  (assessment_identity T β v hb i).symm

def rowMean (u : Valuation S) (ω : Menu T.support) : ℝ :=
  ∑ i ∈ ω.val, policy T β v ω i * u i

def flux (u : Valuation S) : RawProfile T.support :=
  fun ω i => (β : ℝ) * policy T β v ω i * (u i - rowMean T β v u ω)

theorem flux_eq (u : Valuation S) (ω : Menu T.support) (i : S) :
    flux T β v u ω i = logitDerivative β v ω.val i u := by
  have er : rowMean T β v u ω = ∑ r, logit β v ω.val r * u r :=
    Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [policy,logitProfile,hr]
  rw [logitDerivative_apply,flux,er]
  rfl

theorem flux_zero (u : Valuation S) (ω : Menu T.support) :
    ∑ i ∈ ω.val, flux T β v u ω i = 0 := by
  simp only [flux,mul_assoc,← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,policy_sum,one_mul]
  exact sub_self _

def variance (u : Valuation S) : ℝ :=
  ∑ ω : Menu T.support, T.parameters.mass ω *
    ∑ i ∈ ω.val, (β : ℝ) * policy T β v ω i * (u i - rowMean T β v u ω)^2

theorem variance_nonneg (u : Valuation S) : 0 ≤ variance T β v u :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le
    (Finset.sum_nonneg fun i hi => mul_nonneg
      (mul_nonneg β.coe_nonneg (policy_pos T β v ω i hi).le) (sq_nonneg _))

theorem variance_zero (hβ : 0 < (β : ℝ)) {u : Valuation S} (h : variance T β v u = 0)
    (ω : Menu T.support) (i : S) (hi : i ∈ ω.val) :
    u i = rowMean T β v u ω := by
  let f (ξ : Menu T.support) (j : S) :=
    (β : ℝ) * policy T β v ξ j * (u j - rowMean T β v u ξ)^2
  have hp (ξ : Menu T.support) (j) (hj : j ∈ ξ.val) : 0 ≤ f ξ j :=
    mul_nonneg (mul_nonneg β.coe_nonneg (policy_pos T β v ξ j hj).le) (sq_nonneg _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ξ _ => mul_nonneg (T.parameters.mass_pos ξ).le
      (Finset.sum_nonneg (hp ξ)))).mp h ω (Finset.mem_univ _)
  have hr := (mul_eq_zero.mp he).resolve_left (T.parameters.mass_pos ω).ne'
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (hp ω)).mp hr i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_pos hβ (policy_pos T β v ω i hi)).ne'))

end CQL.Competitive
