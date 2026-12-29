module

public import CQL.Dynamics.LowTraceBounds
public import CQL.Equilibrium.LowTraceComparison
public import CQL.Equilibrium.LowTraceOdds
import Mathlib.Tactic.Ring

/-!
# December D.11, strict limits and expanding roots off the strict branches

For each fixed admissible shift, every sequence of SVE without expanding
roots at diverging sensitivities has a subsequence converging to a strict
selector and its consistent valuation. Strictness is only within menus.
The transfer to the second field is on the relative simplex tangent.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (h : Assumptions T) {z : ℝ} {β : Sensitivity} {v : Valuation S}

def lowTraceConstant (z : ℝ) : ℝ :=
  (Fintype.card S : ℝ) * payoffRange (shift T z) / (leastSingletonMass T * lowTraceGap T z)

/-- The numerator uses the range of the shifted payoffs. -/
theorem low_trace_selector_bound (hz : z < -payoffRange T / hittingGap T h)
    (hβ : 0 < (β : ℝ)) (hv : IsSVE (shift T z) β v)
    (hn : ∀ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v), w.re ≤ 0)
    {a : Selector T.support} (ha : IsModalSelector (logitProfile T.support β v) a) :
    ‖v - selectorValues T a z‖ ≤ lowTraceConstant T z / (β : ℝ) := by
  refine (selector_error_le_deficit T h a hv).trans ?_
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (low_trace_bound T h hz hβ hn ha)
      (payoffRange_nonneg (shift T z))) (leastSingletonMass_pos T h).le) ?_
  unfold lowTraceConstant
  exact le_of_eq (by ring)

/-- On a common tail every modal selector of every SVE without an
expanding root is a strict winner at its own frozen valuation. -/
theorem eventually_low_trace_strict (hz : z < -payoffRange T / hittingGap T h) :
    ∀ᶠ β : Sensitivity in atTop, ∀ v, IsSVE (shift T z) β v →
      (∀ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v), w.re ≤ 0) →
      ∀ a : Selector T.support, IsModalSelector (logitProfile T.support β v) a →
        IsStrictSelector T.support (selectorValues T a z) a ∧
        IsVE (shift T z) (selectorValues T a z) (pureProfile a) := by
  have ht : Tendsto (fun b : Sensitivity => (b : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    eventually_strict_of_deficit T (lowTraceConstant T z) (lowTraceGap_pos T h hz)] with b hb strict
  intro u hu hn a ha
  have hs := strict _ u a (low_trace_selector_bound T h hz hb hu hn ha)
    (low_trace_bound T h hz hb hn ha)
  exact ⟨hs,(hs.greedy_iff _).mpr rfl,selectorValues_balance T h.singleton a z⟩

private theorem profile_tendsto_of_deficit {q : ℕ → ChoiceProfile T.support}
    (a : Selector T.support) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, selectorDeficit T (q n) a ≤ f n) :
    Tendsto q atTop (𝓝 (pureProfile a)) := by
  apply tendsto_subtype_rng.mpr
  refine tendsto_pi_nhds.mpr fun ω => tendsto_pi_nhds.mpr fun i => ?_
  have hlim := hf.div_const (T.parameters.mass ω)
  rw [zero_div] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [hbound] with n hn
  rw [Real.dist_eq]
  refine (modal_coordinate_bound (q n) a ω i).trans ?_
  apply (le_div_iff₀ (T.parameters.mass_pos ω)).mpr
  rw [mul_comm]
  exact (weighted_row_le_deficit T (q n) a ω).trans hn

/-- D.11, lines 4869–4876. Along one subsequence a fixed modal selector
works on every menu, and the valuation and policy both converge. -/
theorem low_trace_strict_subsequence (hz : z < -payoffRange T / hittingGap T h)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} (hb : Tendsto b atTop atTop)
    (hs : ∀ n, IsSVE (shift T z) (b n) (u n))
    (hn : ∀ n, ∀ w ∈ complexCharacteristicRoots
      (normalizedJacobian (shift T z) (b n) (u n)), w.re ≤ 0) :
    ∃ (φ : ℕ → ℕ) (a : Selector T.support), StrictMono φ ∧
      (∀ k, IsModalSelector (logitProfile T.support (b (φ k)) (u (φ k))) a) ∧
      IsStrictSelector T.support (selectorValues T a z) a ∧
      IsVE (shift T z) (selectorValues T a z) (pureProfile a) ∧
      Tendsto (u ∘ φ) atTop (𝓝 (selectorValues T a z)) ∧
      Tendsto (fun k => logitProfile T.support (b (φ k)) (u (φ k))) atTop (𝓝 (pureProfile a)) := by
  have hall : ∀ᶠ n in atTop, ∃ a : Selector T.support,
      IsModalSelector (logitProfile T.support (b n) (u n)) a :=
    .of_forall fun _ => modalSelector_exists _
  obtain ⟨a,ha⟩ := frequently_exists.mp hall.frequently
  obtain ⟨φ,hφ,hsel⟩ := extraction_of_frequently_atTop ha
  have hb' := hb.comp hφ.tendsto_atTop
  have ht : Tendsto (fun k => (b (φ k) : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hb'
  obtain ⟨k,hk⟩ := (hb'.eventually (eventually_low_trace_strict T h hz)).exists
  obtain ⟨strict,eq⟩ := hk _ (hs (φ k)) (hn (φ k)) a (hsel k)
  refine ⟨φ,a,hφ,hsel,strict,eq,?_,?_⟩
  · refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (ht.const_div_atTop (lowTraceConstant T z)))
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    exact (dist_eq_norm _ _).trans_le
      (low_trace_selector_bound T h hz hj (hs (φ j)) (hn (φ j)) (hsel j))
  · refine profile_tendsto_of_deficit T a
      ((ht.atTop_mul_const (lowTraceGap_pos T h hz)).const_div_atTop (Fintype.card S : ℝ)) ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    exact low_trace_bound T h hz hj (hn (φ j)) (hsel j)

/-- Every convergent sequence as above has a menu-wise strict VE limit. -/
theorem low_trace_strict_limit (hz : z < -payoffRange T / hittingGap T h)
    {b : ℕ → Sensitivity} {u : ℕ → Valuation S} (hb : Tendsto b atTop atTop)
    (hs : ∀ n, IsSVE (shift T z) (b n) (u n))
    (hn : ∀ n, ∀ w ∈ complexCharacteristicRoots
      (normalizedJacobian (shift T z) (b n) (u n)), w.re ≤ 0)
    (hu : Tendsto u atTop (𝓝 v)) :
    MenuWiseStrict T.support v ∧ v ∈ veSet (shift T z) := by
  obtain ⟨φ,a,hφ,_,strict,eq,lim,_⟩ := low_trace_strict_subsequence T h hz hb hs hn
  rw [tendsto_nhds_unique (hu.comp hφ.tendsto_atTop) lim]
  exact ⟨(menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨a,strict⟩,pureProfile a,eq⟩

/-- D.11, lines 4878–4886. The threshold is chosen after z and U and
before the sensitivity and the SVE. Both Jacobians have the same
expanding complex root. -/
theorem low_shift_others_unstable (hz : z < -payoffRange T / hittingGap T h)
    {U : Set (Valuation S)} (hU : IsOpen U)
    (covers : {u | MenuWiseStrict T.support u ∧ u ∈ veSet (shift T z)} ⊆ U) :
    ∃ B : Sensitivity, ∀ β ≥ B, ∀ v, IsSVE (shift T z) β v → v ∉ U →
      ∃ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v),
        0 < w.re ∧ w ∈ complexCharacteristicRoots (jointTangentJacobian (shift T z) β v) := by
  suffices tail : ∃ B : Sensitivity, ∀ β ≥ B, ∀ v, IsSVE (shift T z) β v → v ∉ U →
      ∃ w ∈ complexCharacteristicRoots (normalizedJacobian (shift T z) β v), 0 < w.re by
    obtain ⟨B,hB⟩ := tail
    refine ⟨B,fun b hb u hs hout => ?_⟩
    obtain ⟨w,hw,hpos⟩ := hB b hb u hs hout
    exact ⟨w,hw,hpos,by rw [jointTangentJacobian_complexRoots]
                        exact Multiset.mem_add.mpr (Or.inl hw)⟩
  by_contra! hfail
  choose b hb u hs hout hn using fun n : ℕ => hfail n
  have ht := tendsto_atTop_mono hb tendsto_natCast_atTop_atTop
  obtain ⟨φ,a,_,_,strict,eq,lim,_⟩ := low_trace_strict_subsequence T h hz ht hs hn
  have mem : selectorValues T a z ∈ U :=
    covers ⟨(menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨a,strict⟩,pureProfile a,eq⟩
  obtain ⟨k,hk⟩ := (lim.eventually (hU.mem_nhds mem)).exists
  exact hout (φ k) hk

end CQL.HighSingleton
