module

public import CQL.Dynamics.CompetitiveVariance
public import CQL.Dynamics.NormalizedChainSets

/-!
# Normalized rate of the competitive potential

When the potential derivative vanishes, a class can still have
nonzero drift. The assessment at that valuation is an equilibrium
with the same policy and the same potential.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
variable (β : Sensitivity) {b : S → ℝ} (v : Valuation S)

def normalizedValue (b : S → ℝ) (w : Valuation S) : ℝ :=
  potential T β b (policy T β w)

def normalizedRate (w : Valuation S) : ℝ :=
  variance T β w (normalizedDrift T β w)

theorem normalized_pairing (hb : Benchmark T b) (hβ : 0 < (β : ℝ)) :
    pairing T β b (policy T β v) (flux T β v (normalizedDrift T β v)) =
      normalizedRate T β v := by
  let c (ω : Menu T.support) :=
    rowMean T β v (normalizedDrift T β v) ω -
      (β : ℝ)⁻¹ * (1 - Real.log (logitDenom β v ω.val))
  rw [pairing_shift T β b _ _ c (flux_zero T β v _)]
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (T.parameters.mass ω * ·)
  apply Finset.sum_congr rfl
  intro i hi
  have he : marginal T b (policy T β v) i - (β : ℝ)⁻¹ *
      (1 + Real.log (policy T β v ω i)) - c ω =
      normalizedDrift T β v i - rowMean T β v (normalizedDrift T β v) ω := by
    rw [marginal_policy T β v hb,log_policy T β v ω hi]
    simp only [c,normalizedDrift,Pi.sub_apply]
    field_simp
    ring
  rw [he,flux]
  ring

theorem normalized_derivative (hb : Benchmark T b) (hβ : 0 < (β : ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => normalizedValue T β b (normalizedFlow T β s v))
      (normalizedRate T β (normalizedFlow T β t v)) (Ici 0) t := by
  rw [← normalized_pairing T β _ hb hβ]
  apply derivative_potential T β b (policy_pos T β _)
  intro ω i _
  rw [flux_eq]
  exact (hasFDerivAt_logit β _ ω.val i).comp_hasDerivWithinAt t
    (normalizedFlow_trajectory T β v t ht)

theorem normalizedValue_cont (b : S → ℝ) : Continuous (normalizedValue T β b) :=
  continuousOn_univ.mp (potential_continuousOn T β b (q := policy T β)
    (fun w _ => policy_pos T β w) (fun ω i _ => (policy_cont T β ω i).continuousOn))

theorem normalizedRate_cont : Continuous (normalizedRate T β) := by
  have h (i : S) : Continuous (fun w => normalizedDrift T β w i) :=
    (continuous_apply i).comp (contDiff_normalizedDrift T β).continuous
  have hm (ω : Menu T.support) :
      Continuous (fun w => rowMean T β w (normalizedDrift T β w) ω) :=
    continuous_finsetSum _ fun i _ => (policy_cont T β ω i).mul (h i)
  exact continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_finsetSum _
    fun i _ => (continuous_const.mul (policy_cont T β ω i)).mul (((h i).sub (hm ω)).pow 2))

theorem policy_shift (u : Valuation S) (h : ∀ ω : Menu T.support, ∀ i ∈ ω.val,
    u i = rowMean T β v u ω) :
    policy T β (v + u) = policy T β v := by
  funext ω i
  change logit β (v + u) ω.val i = logit β v ω.val i
  by_cases hi : i ∈ ω.val
  · rw [← logit_add_const β v (rowMean T β v u ω),logit_of_mem _ _ hi,
      logit_of_mem _ _ hi,Pi.add_apply,h ω i hi]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Pi.add_apply,h ω j hj]
  · simp [hi]

theorem zero_rate_policy (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0) :
    policy T β (assessment T β v) = policy T β v := by
  have he : assessment T β v = v + normalizedDrift T β v := by
    rw [normalizedDrift,add_sub_cancel]
  rw [he]
  exact policy_shift T β v _ (variance_zero T β v hβ hz)

theorem zero_rate_equilibrium (hβ : 0 < (β : ℝ)) (hz : normalizedRate T β v = 0) :
    IsSVE T β (assessment T β v) := by
  have he : logitProfile T.support β (assessment T β v) = logitProfile T.support β v :=
    Subtype.ext (zero_rate_policy T β v hβ hz)
  have heq : ∀ w, assessment T β w = fun i => profileRewardMass T
      (logitProfile T.support β w) i / selectionMass T (logitProfile T.support β w) i :=
    fun _ => rfl
  exact (show assessment T β (assessment T β v) = assessment T β v from
    (heq _).trans ((congrArg (fun q => fun i =>
      profileRewardMass T q i / selectionMass T q i) he).trans (heq v).symm)).symm

end CQL.Competitive
