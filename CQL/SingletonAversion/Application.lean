module

public import CQL.SingletonAversion.Singleton
public import CQL.Dynamics.SingletonHitBranches

/-!
# Choice aversion and affinity, December 24, §5.2, physical page 42

The predictions use Theorem 5(ii) and the hitting-set branches of
Theorem 6. The sensitivity threshold for the latter may depend on the
chosen negative shift.
-/

@[expose] public section
noncomputable section
namespace CQL.SingletonAversion
open HighSingleton Filter
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- One supported competitive menu mixes at the global minimum. -/
def LimitingIndifference : Prop :=
  ∃ (path : Sensitivity → Valuation S) (v : Valuation S) (q : ChoiceProfile T.support),
    (∀ β u, IsSVE T β u ↔ u = path β) ∧ Tendsto path atTop (𝓝 v) ∧
    Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q) ∧
    IsVE T v q ∧ ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧
      ∀ s ∈ ω.val, (∀ r, v s ≤ v r) ∧ 0 < q.val ω s

/-- Distinct stable branches and strict limits, with the same winners in each
supported menu along the common tail. -/
def StableHittingSets : Prop :=
  ∃ (a : ↥(hittingFamily T) → Selector T.support) (u : ↥(hittingFamily T) → Valuation S)
    (p : ↥(hittingFamily T) → Sensitivity → Valuation S) (B : Sensitivity),
    Function.Injective u ∧
    (∀ H, competitiveWinners T (a H) = H.val ∧
      IsStrictSelector T.support (u H) (a H) ∧ IsVE T (u H) (pureProfile (a H)) ∧
      MenuWiseStrict T.support (u H) ∧ (∀ i ∈ H.val, ∀ j ∉ H.val, u H j < u H i) ∧
      Tendsto (p H) atTop (𝓝 (u H))) ∧
    ∀ β ≥ B, Function.Injective (fun H => p H β) ∧
      ∀ H, IsStrictSelector T.support (p H β) (a H) ∧ IsSVE T β (p H β) ∧
        LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
          (p H β, propensity T β (p H β))

theorem positive_shifts (h : Assumptions T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z > B, LimitingIndifference (shift T z) := by
  obtain ⟨B, hb, high⟩ := highShift_main T h
  refine ⟨B, hb, fun z hz => ?_⟩
  obtain ⟨path, v, q, hu, hl⟩ := high z hz
  exact ⟨path, v, q, fun β => (hu β).1, hl⟩

theorem negative_shift (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    StableHittingSets (shift T z) := by
  obtain ⟨a, V, p, B, hb⟩ := hitting_branches T h hz
  have limit (H : ↥(hittingFamily T)) := hit_selector_ve T h (hb.1 H).1 hz
  refine ⟨a, fun H => selectorValues T (a H) z, p, B, ?_, ?_, ?_⟩
  · intro H K he
    change selectorValues T (a H) z = selectorValues T (a K) z at he
    have hs := (limit H).1
    rw [he] at hs
    exact Subtype.ext (distinct_strict_selectors T h (hb.1 H).1 (hb.1 K).1 hs (limit K).1)
  · intro H
    obtain ⟨ha, _, _, ht⟩ := hb.1 H
    obtain ⟨hs, he, hm, hi⟩ := limit H
    exact ⟨ha.winners, hs, he, hm, hi, ht⟩
  · intro β hβ
    have point (H : ↥(hittingFamily T)) := ((hb.2.2 β hβ).2 H).2.1
    refine ⟨?_, fun H => ⟨(point H).2.1, (point H).1.1, (point H).1.2.2⟩⟩
    intro H K he
    change p H β = p K β at he
    have hs := (point H).2.1
    rw [he] at hs
    exact Subtype.ext (distinct_strict_selectors T h (hb.1 H).1 (hb.1 K).1 hs (point K).2.1)

/-- Both predictions for every finite reduced tree satisfying Assumption 3.1. -/
theorem predictions (h : Assumptions T) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ z > B, LimitingIndifference (shift T z)) ∧
    (∃ L : ℝ, L ≤ 0 ∧ ∀ z < L, StableHittingSets (shift T z)) :=
  ⟨positive_shifts T h, -payoffRange T / hittingGap T h,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (payoffRange_nonneg T)) (hittingGap_pos T h).le,
    fun _ hz => negative_shift T h hz⟩

/-- Apply the predictions to the actual menu-dependent adjustment before reduction. -/
theorem physical_predictions {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)
    (μ : PhysicalMenu A → A → ℝ) (h : Assumptions (tree D μ)) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ z > B,
      LimitingIndifference (tree D (addCommon μ (singletonBonus D.classOf z)))) ∧
    (∃ L : ℝ, L ≤ 0 ∧ ∀ z < L,
      StableHittingSets (tree D (addCommon μ (singletonBonus D.classOf z)))) := by
  simp only [singleton_tree]
  exact predictions (tree D μ) h

end CQL.SingletonAversion
