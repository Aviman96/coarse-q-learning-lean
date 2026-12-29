module

public import CQL.LowPriority.Priority
public import CQL.ShiftGraph.Application
public import CQL.Dynamics.LowTrace

/-! # The three numerical bounds on one tail, with arbitrary modal tie rules -/

@[expose] public section
noncomputable section
namespace CQL.LowPriority
open HighSingleton Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
    (h : Assumptions T) {z : ℝ} {β : Sensitivity} {v : Valuation S}

theorem favorable (hz : z < -payoffRange T / hittingGap T h)
    (β : Sensitivity) (v : Valuation S) (i : S) (m : Menu T.support)
    (hm : m ∈ competitive T i) :
    assessment (shift T z) β v i < payoff0 (shift T z) m.val i :=
  sub_pos.mp ((lowTraceGap_pos T h hz).trans_le
    (low_shift_assessment_surplus T h hz β v i m hm))

theorem modal_comparison (hz : z < -payoffRange T / hittingGap T h) (hb : 0 < (β : ℝ))
    (hv : IsSVE (shift T z) β v)
    (hn : ∀ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v), w.re ≤ 0)
    {a : Selector T.support} (ha : IsModalSelector (logitProfile T.support β v) a) :
    (∀ i, v i - selectorValues T a z i =
      (∑ m ∈ menusFor T.support i, T.parameters.mass m *
        (logit β v m.val i - (pureProfile a).val m i) *
        (payoff0 (shift T z) m.val i - selectorValues T a z i)) / propensity T β v i) ∧
    selectorDeficit T (logitProfile T.support β v) a ≤
      (Fintype.card S : ℝ) / ((β : ℝ) * lowTraceGap T z) ∧
    ‖v - selectorValues T a z‖ ≤ lowTraceConstant T z / (β : ℝ) :=
  ⟨selector_residual T h a hv,low_trace_bound T h hz hb hn ha,
    low_trace_selector_bound T h hz hb hv hn ha⟩

theorem strict_limit (hz : z < -payoffRange T / hittingGap T h)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} (hb : Tendsto b atTop atTop)
    (hs : ∀ n, IsSVE (shift T z) (b n) (u n))
    (hn : ∀ n, ∀ w ∈ complexCharacteristicRoots
      (normalizedJacobian (shift T z) (b n) (u n)), w.re ≤ 0)
    (hu : Tendsto u atTop (𝓝 v)) :
    MenuWiseStrict T.support v ∧ v ∈ veSet (shift T z) :=
  low_trace_strict_limit T h hz hb hs hn hu

theorem simultaneous_counts (hz : z < -payoffRange T / hittingGap T h) :
    ∃ V p B, BranchClassification (shift T z) (hittingFamily T).card V p B ∧
      ∀ β ≥ B, (sveSet (shift T z) β).Finite ∧
        (hittingFamily T).card ≤ {v | StableAt (shift T z) β v}.ncard ∧
        (hittingFamily T).card - 1 ≤
          {v | IsSVE (shift T z) β v ∧ Expanding (shift T z) β v}.ncard ∧
        2 * (hittingFamily T).card - 1 ≤ (sveSet (shift T z) β).ncard :=
  (ShiftGraph.low_shifts h).1 z hz

end CQL.LowPriority
