module

public import CQL.GenericSelection.Spectrum
public import CQL.GenericSelection.Pointwise
import Mathlib.Tactic.Linarith

/-! # The strict feedback threshold under the stated three-class hypotheses -/

@[expose] public section
noncomputable section
namespace CQL.GenericSelection
open Set Filter MeasureTheory
open scoped Topology
open ThreeClass ThreeArguments Avoidance
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem threshold (hs : Fintype.card S = 3) (hh : Hyperbolic T β)
    (hv : IsSVE T β v) :
    (d T β v < 0 → Expanding T β v 1) ∧
    (0 < d T β v →
      (¬ jointStable T β v ↔ 2 < feedback T β v) ∧
      (2 < feedback T β v → Expanding T β v 2)) := by
  obtain ⟨_,hj,_,hsad,hsrc⟩ := classification T β hs hh v hv
  obtain ⟨a⟩ := T.support.nonempty_class
  have ht := (restoring T β v hs a).2.2
  refine ⟨hsad,fun hd => ⟨?_,fun hf => hsrc hd (ht.mpr hf)⟩⟩
  have hn := (excluded hs hv hh).2 hd
  rw [← ht,hj,and_iff_right hd,not_lt]
  exact ⟨fun h => h.lt_of_ne hn.symm,le_of_lt⟩

theorem corrective (hs : Fintype.card S = 3) (hh : Hyperbolic T β)
    (hc : ∀ u ∈ payoffBox T, ∀ s r, s ≠ r → payoffCrowdingCovariance T β u s r ≤ 0) :
    (∀ v, IsSVE T β v → statistic T β v ≤ -2) ∧
    ∃ v, IsSVE T β v ∧ 0 < d T β v ∧ jointStable T β v := by
  obtain ⟨u,hu,hd⟩ := positive T β hh
  refine ⟨fun _ hv => equilibrium_bound hv hc,u,hu,hd,?_⟩
  apply (classification T β hs hh u hu).2.1.mpr
  exact ⟨hd,(equilibrium_bound hu hc).trans_lt (by norm_num)⟩

theorem test (hs : Fintype.card S = 3) (hh : Hyperbolic T β) :
    ((¬∃ v, IsSVE T β v ∧ jointStable T β v) ↔ Test T β) ∧
    (Test T β ↔ ∀ v, IsSVE T β v → 0 < d T β v → 2 < feedback T β v) := by
  obtain ⟨a⟩ := T.support.nonempty_class
  have ht (w) := (restoring T β w hs a).2.2
  exact ⟨(absence T β hs hh).2,fun h v hv hd => (ht v).mp (h v hv hd),
    fun h v hv hd => (ht v).mpr (h v hv hd)⟩

end CQL.GenericSelection
