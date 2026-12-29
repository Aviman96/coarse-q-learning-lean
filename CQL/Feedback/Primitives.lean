module

public import CQL.Dynamics.CorrectiveAssessment
public import CQL.Examples.IntermediateOpen
public import CQL.Examples.ExchangeableMenus
public import CQL.Equilibrium.HighSensitivity
import Mathlib.Tactic.NormNum

/-!
# Additional primitive sources of self-correction

24 December, §3.5.1, lines 896–900, and Appendix D, lines 4513–4722.
The two sufficient conditions have different valuation domains. The
intermediate-payoff neighborhood is chosen before the sensitivity.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Feedback

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- D.6 gives the sign on ambient space under the incidence comparison
for every ordered co-occurring pair. Equality in the bound is allowed. -/
theorem primitiveComparison
    (hs : ∀ i : S, {i} ∈ T.support.menus)
    (hb : ∀ i j : S, i ≠ j → (pairMenus T i j).Nonempty → {i,j} ∈ T.support.menus)
    (hbound : ∀ i j : S, i ≠ j → ∀ h : (pairMenus T i j).Nonempty,
      primitiveUpperBound T i j h ≤ primitiveLowerBound T i) :
    (∀ β v i j, i ≠ j → payoffCrowdingCovariance T β v i j ≤ 0) ∧
    ∀ β, CovarianceOnBox T β := by
  have hall (β : Sensitivity) (v : Valuation S) (i j : S) (hne : i ≠ j) :=
    payoffCrowdingCovariance_nonpos_of_primitive_bounds T β v i j hs hb hbound hne
  exact ⟨hall, fun β v _ => hall β v⟩

section Intermediate
open IntermediateSingleton

/-- Within each class the singleton payoff is strictly between every
binary payoff and the ternary payoff. -/
def Intermediate (p : Parameters support) : Prop :=
  ∀ s r : Fin 3, s ≠ r →
    payoff0 (atTable p) {s,r} s < payoff0 (atTable p) {s} s ∧
    payoff0 (atTable p) {s} s < payoff0 (atTable p) Finset.univ s

private theorem intermediate_near : ∀ᶠ p in 𝓝 (tree.parameters : Parameters support),
    Intermediate p := by
  unfold Intermediate
  refine eventually_all.mpr fun s => eventually_all.mpr fun r => ?_
  by_cases h : s = r
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  have ht : payoff0 tree Finset.univ s = 2 := by
    rw [show payoff0 tree Finset.univ s = _ from payoff_on wholeRow (Finset.mem_univ s)]
    norm_num [wholeRow, payoffUnits]
  have h₁ : payoff0 tree {s,r} s < payoff0 tree {s} s := by
    rw [binary_payoff h, singleton_payoff]
    exact zero_lt_one
  have h₂ : payoff0 tree {s} s < payoff0 tree Finset.univ s := by
    rw [singleton_payoff, ht]
    norm_num
  have hunit := payoff_cont (unitRow s) s
  filter_upwards [
    (isOpen_lt (payoff_cont (paired s r) s) hunit).mem_nhds
      (x := (tree.parameters : Parameters support)) h₁,
    (isOpen_lt hunit (payoff_cont wholeRow s)).mem_nhds
      (x := (tree.parameters : Parameters support)) h₂] with p hp hq _
  exact ⟨hp, hq⟩

/-- The precise center and the strict primitive comparison giving corrective
feedback despite the higher payoffs available in the grand menu. -/
theorem intermediateCenter :
    IsCenter tree ∧ Intermediate tree.parameters ∧
    (∀ i j, i ≠ j → primitiveUpperBound tree i j (cooccurring i j) < primitiveLowerBound tree i) ∧
    ∀ β, CovarianceOnBox tree β ∧
      (∀ v, IsSVE tree β v ↔ v = fun _ => 32 / 61) ∧
      ∀ ω : Menu tree.support, ∀ i,
        logit β (fun _ => 32 / 61) ω.val i = if i ∈ ω.val then 1 / (ω.val.card : ℝ) else 0 := by
  refine ⟨isCenter_tree, intermediate_near.self_of_nhds, ?_, ?_⟩
  · intro i j h
    rw [upperBound_eq h, lowerBound_eq]
    norm_num
  · intro β
    obtain ⟨hs, _, hu⟩ := finite_center isCenter_tree β
    exact ⟨fun v _ i j h => (hs v i j h).2.2.2.le, isSVE_iff isCenter_tree β, hu⟩

/-- One open neighborhood in the original mass and incidence coordinates.
The limit pair is an ordinary VE, with positive probabilities on every
incidence and a common valuation for all three classes. -/
theorem intermediateRobust :
    ∃ U : Set (Parameters support), IsOpen U ∧ tree.parameters ∈ U ∧
      ∀ p ∈ U, Intermediate p ∧
        (∀ β v s r, s ≠ r → payoffCrowdingCovariance (atTable p) β v s r < 0) ∧
        (∀ v q, IsVE (atTable p) v q → ∀ i j, v i = v j) ∧
        ∃ (path : Sensitivity → Valuation (Fin 3)) (c : ℝ) (q : ChoiceProfile support),
          (∀ β v, IsSVE (atTable p) β v ↔ v = path β) ∧
          Tendsto path atTop (𝓝 (fun _ => c)) ∧
          Tendsto (fun β => logitProfile support β (path β)) atTop (𝓝 q) ∧
          IsVE (atTable p) (fun _ => c) q ∧ ∀ ω s, s ∈ ω.val → 0 < q.val ω s := by
  obtain ⟨U, hU, ht, near⟩ := on_neighborhood
  obtain ⟨V, hV, ho, hv⟩ := mem_nhds_iff.mp intermediate_near
  refine ⟨U ∩ V, hU.inter ho, ⟨ht, hv⟩, ?_⟩
  rintro p ⟨hp, hi⟩
  obtain ⟨hs, he, hu, c, q, hpos, hl⟩ := near p hp
  choose path hf using fun β => (hu β).exists
  obtain ⟨hx, hq⟩ := hl path hf
  have hb : Tendsto (fun n : ℕ => (n : Sensitivity)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨hV hi, hs, he, path, c, q, fun β v =>
    ⟨fun h => (hu β).unique h (hf β), fun e => e.symm ▸ hf β⟩, hx, hq, ?_, hpos⟩
  exact isVE_of_tendsto_logitProfile (atTable p) (u := fun n => path n) hb
    (fun n => hf n) (hx.comp hb) (hq.comp hb)

end Intermediate

/-- D.8 uses the payoff box, without any relative ordering of the benchmark
mean and focal payoffs. Only supported sizes enter the monotonicity test. -/
theorem withoutSingletons (s : S) (c : ℝ) (h : ℕ → ℝ)
    (hm : 2 ≤ (Finset.univ.erase s).card) (hs : ∀ j : S, {j} ∉ T.support.menus)
    (hc : ∀ (ω : Menu T.support) (j : S), j ≠ s → j ∈ ω.val → payoff0 T ω.val j = c)
    (hex : SizeExchangeable T s)
    (hf : ∀ ω : Menu T.support, s ∈ ω.val → payoff0 T ω.val s = h (ω.val.erase s).card)
    (hh : AntitoneOn h (↑(focalSizes T s) : Set ℕ)) :
    ∀ β, CovarianceOnBox T β :=
  payoffCrowdingCovariance_nonpos_of_sizeExchangeable T s c h hm hs hc hex hf hh

open ExchangeableThreeMenus in
/-- The entire three-menu family witnesses (10) with no singleton menus.
The two fixed benchmark coordinates make its ambient interior empty. -/
theorem threeMenuWitness (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (ht : 2 * p + q = 1) :
    let U := tree p q hp hq ht
    (∀ s, {s} ∉ U.support.menus) ∧
    (∀ v, v ∈ payoffBox U ↔ v 0 ∈ Icc (0 : ℝ) 2 ∧ v 1 = 1 ∧ v 2 = 1) ∧
    ∀ β, CovarianceOnBox U β :=
  ⟨(by decide : ∀ s : Fin 3, {s} ∉ ExchangeableThreeMenus.support.menus),
    mem_payoffBox_iff p q hp hq ht, payoffCrowdingCovariance_nonpos p q hp hq ht⟩

end CQL.Feedback
