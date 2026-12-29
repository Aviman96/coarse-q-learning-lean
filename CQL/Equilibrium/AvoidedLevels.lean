module

public import CQL.Core.Equilibrium
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Limits by eventual omission of levels

A bounded continuous observation on a sensitivity tail has a limit if
it eventually misses each level outside a countable set. The threshold
may depend on the level. The conclusion has no definability premise.
-/

@[expose] public section
noncomputable section
namespace CQL.Tail
open Filter Set
open scoped Topology

theorem limit_of_avoided_levels {f : Sensitivity → ℝ} {a : Sensitivity}
    (hc : ContinuousOn f (Ioi a)) {m M : ℝ} (hb : ∀ᶠ t in atTop, f t ∈ Icc m M)
    {D : Set ℝ} (hd : D.Countable) (he : ∀ c ∉ D, ∀ᶠ t in atTop, f t ≠ c) :
    ∃ x : ℝ, Tendsto f atTop (𝓝 x) := by
  let A := {x : ℝ | ∀ᶠ t in atTop, x < f t}
  have hn : A.Nonempty :=
    ⟨m - 1,hb.mono fun _ h => lt_of_lt_of_le (sub_lt_self _ zero_lt_one) h.1⟩
  have ha : BddAbove A := by
    refine ⟨M,?_⟩
    intro x hx
    obtain ⟨t,ht,hb'⟩ := (Filter.Eventually.and hx hb).exists
    exact ht.le.trans hb'.2
  refine ⟨sSup A,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b h
    obtain ⟨x,hx,hb'⟩ := exists_lt_of_lt_csSup hn h
    exact Filter.Eventually.mono hx fun _ ht => hb'.trans ht
  · intro b h
    obtain ⟨c,hcD,hl,hr⟩ := (hd.dense_compl ℝ).exists_between h
    obtain ⟨t,ht⟩ := eventually_atTop.mp ((eventually_gt_atTop a).and (he c hcD))
    have low : ∃ u ≥ t, f u ≤ c := by
      by_contra! hno
      exact hl.not_ge (le_csSup ha (show c ∈ A from eventually_atTop.mpr ⟨t,hno⟩))
    obtain ⟨u,hu,hu'⟩ := low
    refine eventually_atTop.mpr ⟨t,?_⟩
    intro v hv
    by_contra! hhigh
    have hc' : ContinuousOn f (Ici t) := hc.mono fun w hw => (ht w hw).1
    obtain ⟨w,hw,eq⟩ := isPreconnected_Ici.intermediate_value
      (show u ∈ Ici t from hu) hv hc' (show c ∈ Icc (f u) (f v) from ⟨hu',hr.le.trans hhigh⟩)
    exact (ht w hw).2 eq

end CQL.Tail
