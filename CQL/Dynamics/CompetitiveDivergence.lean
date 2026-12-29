module

public import CQL.Dynamics.CompetitiveHistory

/-!
# Entropy production for the actual history of joint valuations

On the invariant set each marginal value is the current valuation. The
row-normalizing constants drop out of the derivative, leaving the sum of
symmetrized relative entropies. The sign calculation only uses positive
entries of the two supported policies.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (hK : IsJointChainSet T β K) {p : Valuation S × Valuation S} {b : S → ℝ}

def divergence (a b : ℝ) : ℝ := (Real.log a - Real.log b) * (a - b)

theorem divergence_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    0 < divergence a b := by
  rcases h.lt_or_gt with he|he
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log ha he)) (sub_neg.mpr he)
  · exact mul_pos (sub_pos.mpr (Real.log_lt_log hb he)) (sub_pos.mpr he)

theorem divergence_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ divergence a b := by
  by_cases h : a = b
  · simp [divergence,h]
  · exact (divergence_pos ha hb h).le

def historyValue (b : S → ℝ) (z : E) : ℝ := potential T β b (history hK z)

def historyRate (z : E) : ℝ :=
  (β : ℝ)⁻¹ * ∑ ω : Menu T.support, T.parameters.mass ω *
    ∑ i ∈ ω.val, divergence (policy T β z.1 ω i) (history hK z ω i)

theorem historyValue_cont (b : S → ℝ) : ContinuousOn (historyValue hK b) K :=
  potential_continuousOn T β b (q := history hK) (fun _ hz => history_pos hK hz)
    (fun ω i _ => history_cont hK ω i)

theorem history_pairing (hb : Benchmark T b) (hβ : 0 < (β : ℝ)) (hp : p ∈ K) :
    pairing T β b (history hK p) (change hK p) = historyRate hK p := by
  let c (ω : Menu T.support) :=
    -(β : ℝ)⁻¹ * (1 - Real.log (logitDenom β p.1 ω.val))
  rw [pairing_shift T β b _ _ c (change_sum hK hp),historyRate,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [mul_left_comm (β : ℝ)⁻¹]
  apply congrArg (T.parameters.mass ω * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [marginal_history hK hb hp,divergence,log_policy T β p.1 ω hi]
  simp only [c,change,Pi.sub_apply]
  field_simp
  ring

theorem history_derivative (hb : Benchmark T b) (hβ : 0 < (β : ℝ)) :
    hK.HasRate (historyValue hK b) (historyRate hK) := by
  intro z hz t
  have ht := (hK.orbit_spec hz).2.1 t
  rw [← history_pairing hK hb hβ ht]
  apply hasDerivWithinAt_univ.mp
  exact derivative_potential T β b (q := fun s => history hK (hK.orbit z s))
    (history_pos hK ht) (fun ω i _ => (history_rate hK ω i z hz t).hasDerivWithinAt)

theorem historyRate_nonneg (hp : p ∈ K) : 0 ≤ historyRate hK p :=
  mul_nonneg (inv_nonneg.mpr β.coe_nonneg) (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (T.parameters.mass_pos ω).le (Finset.sum_nonneg fun i hi =>
      divergence_nonneg (policy_pos T β p.1 ω i hi) (history_pos hK hp ω i hi)))

theorem history_eq_policy (hβ : 0 < (β : ℝ)) (hp : p ∈ K) (hr : historyRate hK p = 0) :
    history hK p = policy T β p.1 := by
  have hs := (mul_eq_zero.mp hr).resolve_left (inv_pos.mpr hβ).ne'
  let d (ω : Menu T.support) (i : S) :=
    divergence (policy T β p.1 ω i) (history hK p ω i)
  have hn (ω : Menu T.support) (i : S) (hi : i ∈ ω.val) : 0 ≤ d ω i :=
    divergence_nonneg (policy_pos T β p.1 ω i hi) (history_pos hK hp ω i hi)
  funext ω i
  by_cases hi : i ∈ ω.val
  · have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ =>
      mul_nonneg (T.parameters.mass_pos ξ).le (Finset.sum_nonneg (hn ξ))).mp hs ω
        (Finset.mem_univ _)
    have hsum := (mul_eq_zero.mp hrow).resolve_left (T.parameters.mass_pos ω).ne'
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (hn ω)).mp hsum i hi
    by_contra he
    exact (divergence_pos (policy_pos T β p.1 ω i hi) (history_pos hK hp ω i hi)
      (Ne.symm he)).ne' hzero
  · simp [history,IsJointChainSet.past,policy,logitProfile,hi]

theorem history_equilibrium (hb : Benchmark T b) (hβ : 0 < (β : ℝ)) (hp : p ∈ K)
    (hr : historyRate hK p = 0) : IsSVE T β p.1 := by
  funext i
  rw [← marginal_policy T β _ hb,← history_eq_policy hK hβ hp hr,marginal_history hK hb hp]

end CQL.Competitive
