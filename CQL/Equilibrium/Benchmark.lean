module

public import CQL.Equilibrium.ResponseMatrix

/-!
# Constant competitive payoffs and the response of the assessment

Appendix C, lines 3508–3518 and the matrix identity in C.3. Unsupported
singletons have zero mass. A class that never competes permits any choice
of the baseline. Both formulas hold at zero sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Matrix
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def Benchmark (b : S → ℝ) : Prop :=
  ∀ i (ω : Menu T.support), i ∈ ω.val → 2 ≤ ω.val.card → payoff0 T ω.val i = b i

theorem benchmark_iff : ConstantCompetitivePayoffs T ↔ ∃ b, Benchmark T b := by
  constructor
  · intro h
    choose b hb using h
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩ i
    exact ⟨b i,hb i⟩

def premium (b : S → ℝ) (i : S) : ℝ := mass0 T {i} * (payoff0 T {i} i - b i)

omit [Fintype S] [DecidableEq S] in
private theorem alone {i : S} {ω : Finset S} (hi : i ∈ ω) (hc : ¬ 2 ≤ ω.card) :
    ω = {i} := by
  exact Finset.Subset.antisymm
    (fun _ hj => Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp (by omega) hj hi))
    (Finset.singleton_subset_iff.mpr hi)

variable (β : Sensitivity) (v : Valuation S) {b : S → ℝ}

theorem reward_identity (hb : Benchmark T b) (i : S) :
    rewardMass T β v i = b i * propensity T β v i + premium T b i := by
  rw [← sub_eq_iff_eq_add',rewardMass,profileRewardMass,propensity,selectionMass,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  let F (ω : Menu T.support) := T.parameters.mass ω * logit β v ω.val i * payoff0 T ω.val i -
    b i * (T.parameters.mass ω * logit β v ω.val i)
  change ∑ ω ∈ menusFor T.support i, F ω = premium T b i
  have off (ω : Menu T.support) (hω : ω ∈ menusFor T.support i) (hne : ω.val ≠ {i}) :
      F ω = 0 := by
    have hc : 2 ≤ ω.val.card := Classical.byContradiction fun h => hne (alone (mem_menusFor.mp hω) h)
    unfold F
    rw [hb i ω (mem_menusFor.mp hω) hc]
    ring
  by_cases hs : {i} ∈ T.support.menus
  · let row : Menu T.support := ⟨{i},hs⟩
    rw [Finset.sum_eq_single_of_mem row (mem_menusFor.mpr (Finset.mem_singleton_self i))
      (fun ω hω hne => off ω hω (fun e => hne (Subtype.ext e)))]
    simp only [F,row,premium,mass0_of_mem T hs,logit_singleton,ite_true]
    ring
  · rw [Finset.sum_eq_zero fun ω hω => off ω hω (fun h => hs (h ▸ ω.property)),
      premium,mass0_of_notMem T hs,zero_mul]

theorem assessment_identity (hb : Benchmark T b) (i : S) :
    assessment T β v i = b i + premium T b i / propensity T β v i := by
  rw [assessment,reward_identity T β v hb,add_div,
    mul_div_cancel_right₀ _ (propensity_pos T β v i).ne']

def weight (b : S → ℝ) (i : S) : ℝ := -premium T b i / (propensity T β v i)^2

theorem derivative_response (hb : Benchmark T b) (i j : S) :
    fderiv ℝ (assessment T β) v (Pi.single j 1) i =
      weight T β v b i * response T β v i j := by
  rw [assessment_partial_eq_centered_sub T β v i j (if i = j then 1 else 0),
    response_apply,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  have hi := mem_menusFor.mp hω
  by_cases hc : 2 ≤ ω.val.card
  · rw [hb i ω hi hc,assessment_identity T β v hb,conditionalWeight,weight]
    ring
  · rw [alone hi hc,logit_singleton]
    simp [eq_comm]

theorem normalized_matrix (hb : Benchmark T b) :
    LinearMap.toMatrix' (normalizedJacobian T β v) =
      diagonal (weight T β v b) * response T β v - 1 := by
  ext i j
  change fderiv ℝ (assessment T β) v (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i = _
  rw [derivative_response T β v hb,Matrix.sub_apply,diagonal_mul,Matrix.one_apply,
    Pi.single_apply]

end CQL.Regularity
