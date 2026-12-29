module

public import CQL.ShiftGraph.Singleton
public import CQL.Ends.Main
public import CQL.Direct.LowShiftCounts
public import CQL.Dynamics.SingletonHitBranches

/-!
# Continuity and sign on the actual stable branches

The menu classification uses local uniqueness and disjoint open
neighborhoods. On the common high interval these solutions locally
agree with analytic sections, so the same label can be followed
throughout the interval.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.Folds CQL.Critical CQL.HighSingleton CQL.ExpTangent CQL.Degree CQL.Ends CQL.Tail
open CQL.Regularity Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {A B D : Sensitivity} {n : ℕ}

theorem menu_selection {U : Set (Valuation S)} {f : Sensitivity → Valuation S}
    (ho : IsOpen U) (h : ∀ t ≥ D, f t ∈ U ∧ IsSVE T t (f t) ∧
      ∀ w ∈ U, IsSVE T t w → w = f t)
    {b : Fin n → ℝ → Valuation S} (hs : Sections T (Ioi (B:ℝ)) b)
    (hB : B ≤ A) (hD : D ≤ A) : Selection T A f := by
  refine ⟨?_,fun t ht => (h t (hD.trans ht.le)).2.1⟩
  intro t ht
  change A < t at ht
  have htB := hB.trans_lt ht
  have hpt := h t (hD.trans ht.le)
  obtain ⟨j,hj⟩ := (hs.2 t htB).2.symm.subset hpt.2.1
  let u : Sensitivity → Valuation S := fun s => b j s
  change u t = f t at hj
  have hsel : Selection T B u := selection hs j
  have hct : ContinuousAt u t :=
    hsel.continuous.continuousAt (isOpen_Ioi.mem_nhds htB)
  have he : u =ᶠ[𝓝 t] f := by
    have hm : u t ∈ U := hj.symm ▸ hpt.1
    filter_upwards [eventually_gt_nhds ht,hct.eventually (ho.mem_nhds hm)] with s hu hv
    exact (h s (hD.trans hu.le)).2.2 _ hv (hsel.equilibrium s (hB.trans_lt hu))
  exact (hct.congr he).continuousWithinAt

theorem stable_index (h : IsGreatest (insert (0:ℝ) (exceptional T)) (B:ℝ))
    {β : Sensitivity} (hβ : B < β) {v : Valuation S} (hs : StableAt T β v) :
    equilibriumIndex T β v = 1 := by
  have hn : (β:ℝ) ∉ exceptional T :=
    fun he => hβ.not_ge (h.2 (mem_insert_of_mem _ he))
  have hh := (hyperbolic_outside T hn hs.1).1
  rw [regular_rule T β hs.1 (det_ne_of_hyperbolic _ hh),
    ite_eq_left (positive_of_stable T β v hs hh)]

end CQL.ShiftGraph
