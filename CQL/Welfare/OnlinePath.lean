module

public import CQL.Welfare.OnlineReward
public import CQL.Welfare.OnlineCalibration
public import CQL.Core.ParameterSpace

/-!
# Persistent path loss under endpoint calibration

Corollary F.5 and its fixed-support perturbation consequence,
Appendix F, lines 3985–4041, PDF p. 100.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace CQL.OnlineWelfare

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Corollary F.5. Only the two endpoints are calibrated. The common binary
rule constrains exactly the witnessing menus, including when other menus
have more than two alternatives. -/
theorem path_bounds (X : Process T P) {b : Selector T.support} {d : ℕ} (p : EfficientPath b d)
    (best : UniqueBest T b) (acyclic : ComparisonAcyclic (EfficientEdge b)) (hd : 2 ≤ d)
    (separated : payoffMax T (p.node 0) < payoffMin T (p.node (Fin.last d)))
    (first : X.IntervalCalibrated (p.node 0)) (last : X.IntervalCalibrated (p.node (Fin.last d)))
    (policy : X.UsesLogit ∨ X.UsesPathBinary p) :
    X.Bounds (coarseWelfare T - p.cost T) := by
  have ordered : ∀ᵐ x ∂P, ∀ᶠ k in atTop, X.score k x (p.node 0) < X.score k x (p.node (Fin.last d)) := by
    filter_upwards [first, last] with x hf hl
    exact eventually_lt_of_interval_calibration (payoffMin_le_max T _) (payoffMin_le_max T _)
      separated hf hl
  apply X.bounds_of_eventual_welfare
  rcases policy with ⟨β, _, implements⟩ | ⟨Q, _, binary, implements⟩
  · filter_upwards [ordered, implements] with x horder hlogit
    filter_upwards [horder] with k hk
    rw [hlogit k]
    exact p.welfare_logit_le_coarseWelfare_sub_cost T best acyclic hd (β k x) (X.score k x) hk.le
  · filter_upwards [ordered, implements] with x horder hrow
    filter_upwards [horder] with k hk
    exact p.welfare_binary_le_coarseWelfare_sub_cost T best acyclic hd (Q k x) (X.score k x)
      (X.profile k x) hk.le (fun i => ⟨binary i, hrow k i⟩)

private theorem continuous_cell {H : MenuSupport S} (w : Menu H) (s : S) (hs : s ∈ w.val) :
    Continuous (fun q : Parameters H => payoff0 ⟨H,q⟩ w.val s) := by
  have cell (q : Parameters H) := payoff0_of_mem (⟨H,q⟩ : ReducedTree S) w.property hs
  simp_rw [cell]
  exact (continuous_apply (⟨w, s, hs⟩ : Incidence H)).comp
    ((parametersHomeomorphProd H).continuous.snd)

private theorem continuous_min {H : MenuSupport S} (s : S) :
    Continuous (fun z : Parameters H => payoffMin ⟨H,z⟩ s) :=
  Continuous.finset_inf'_apply (f := fun (w : Menu H) (q : Parameters H) =>
    payoff0 (⟨H,q⟩ : ReducedTree S) w.val s) (menusFor_nonempty H s)
    (fun w hw => continuous_cell w s (mem_menusFor.mp hw))

private theorem continuous_max {H : MenuSupport S} (s : S) :
    Continuous (fun z : Parameters H => payoffMax ⟨H,z⟩ s) :=
  Continuous.finset_sup'_apply (f := fun (w : Menu H) (q : Parameters H) =>
    payoff0 (⟨H,q⟩ : ReducedTree S) w.val s) (menusFor_nonempty H s)
    (fun w hw => continuous_cell w s (mem_menusFor.mp hw))

private theorem winners_persist {H : MenuSupport S} (q : Parameters H) {b : Selector H}
    (best : UniqueBest ⟨H,q⟩ b) : ∀ᶠ z in 𝓝 q, UniqueBest ⟨H,z⟩ b := by
  change ∀ᶠ z in 𝓝 q, ∀ (w : Menu H) (s : S), s ∈ w.val → s ≠ (b w).val →
    payoff0 ⟨H,z⟩ w.val s < payoff0 ⟨H,z⟩ w.val (b w).val
  apply eventually_all.2
  intro w
  apply eventually_all.2
  intro s
  by_cases hw : s ∈ w.val
  · by_cases he : s = (b w).val
    · exact .of_forall fun _ _ hne => False.elim (hne he)
    · exact ((continuous_cell w s hw).continuousAt.eventually_lt
        (continuous_cell w _ (b w).property).continuousAt (best w s hw he)).mono
        fun _ h _ _ => h
  · exact .of_forall fun _ h _ => False.elim (hw h)

/-- On the full relative parameter space with the same support, all strict
menu winners and the strict endpoint separation persist. Each perturbed
tree has its own positive minimum weighted advantage. -/
theorem path_bounds_nearby {H : MenuSupport S} (q : Parameters H) {b : Selector H}
    {d : ℕ} (p : EfficientPath b d) (hd : 2 ≤ d) (best : UniqueBest ⟨H,q⟩ b)
    (separated : payoffMax ⟨H,q⟩ (p.node 0) < payoffMin ⟨H,q⟩ (p.node (Fin.last d))) :
    ∀ᶠ q' in 𝓝 q, UniqueBest ⟨H,q'⟩ b ∧
      payoffMax ⟨H,q'⟩ (p.node 0) < payoffMin ⟨H,q'⟩ (p.node (Fin.last d)) ∧
      0 < p.cost ⟨H,q'⟩ := by
  filter_upwards [winners_persist q best,
    (continuous_max _).continuousAt.eventually_lt (continuous_min _).continuousAt separated]
    with z hbest hsep
  exact ⟨hbest, hsep, p.cost_pos ⟨H,z⟩ hbest (Nat.zero_lt_two.trans_le hd)⟩

end CQL.OnlineWelfare
