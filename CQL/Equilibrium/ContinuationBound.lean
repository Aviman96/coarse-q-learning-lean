module

public import CQL.Equilibrium.ContinuationEquation

/-!
# Compact bounds for the whole perturbed fiber

December C.3, lines 3731–3739. Under a payoff change of at most d in
sup norm, all assessments remain in the original coordinate intervals
enlarged by d. This bound is independent of mass and sensitivity.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity.Continuation
open Filter Set
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- The finite-product norm sees exactly the supported incidences. -/
theorem incidence_norm_lt_iff {d : ℝ} (hd : 0 < d) (p q : Incidence H → ℝ) :
    ‖q - p‖ < d ↔ ∀ (u : Menu H) (i : S) (hi : i ∈ u.val),
      |q ⟨u,i,hi⟩ - p ⟨u,i,hi⟩| < d := by
  simp only [pi_norm_lt_iff hd,Pi.sub_apply,Real.norm_eq_abs]
  exact ⟨fun h u i hi => h ⟨u,i,hi⟩,fun h ⟨u,i,hi⟩ => h u i hi⟩

/-- All feasible values stay in the same enlargement of the center's box. -/
theorem payoffBox_bound (x y : Point H) {d : ℝ} (hd : ‖y.1.payoff - x.1.payoff‖ ≤ d) :
    payoffBox (tree y) ⊆ Icc (fun i => payoffMin (tree x) i - d)
      (fun i => payoffMax (tree x) i + d) := by
  have bound (i : S) (u : Menu H) (hu : u ∈ menusFor H i) :
      payoffMin (tree x) i - d ≤ payoff0 (tree y) u.val i ∧
        payoff0 (tree y) u.val i ≤ payoffMax (tree x) i + d := by
    have hc : |payoff0 (tree y) u.val i - payoff0 (tree x) u.val i| ≤ d := by
      rw [payoff0_of_mem (tree y) u.property (mem_menusFor.mp hu),
        payoff0_of_mem (tree x) u.property (mem_menusFor.mp hu),← Real.norm_eq_abs]
      exact (norm_le_pi_norm (y.1.payoff - x.1.payoff) ⟨u,i,mem_menusFor.mp hu⟩).trans hd
    have h₁ := payoffMin_le (tree x) i (ω := u) hu
    have h₂ := le_payoffMax (tree x) i (ω := u) hu
    obtain ⟨h₃,h₄⟩ := abs_le.mp hc
    constructor <;> linarith
  intro v hv
  constructor
  · intro i
    exact (show payoffMin (tree x) i - d ≤ payoffMin (tree y) i from
      Finset.le_inf' _ _ fun u hu => (bound i u hu).1).trans (hv.1 i)
  · intro i
    exact (hv.2 i).trans (show payoffMax (tree y) i ≤ payoffMax (tree x) i + d from
      Finset.sup'_le _ _ fun u hu => (bound i u hu).2)

theorem assessment_bound (x y : Point H) {d : ℝ} (hd : ‖y.1.payoff - x.1.payoff‖ ≤ d)
    (v : Valuation S) :
    assessment (tree y) y.2 v ∈ Icc (fun i => payoffMin (tree x) i - d)
      (fun i => payoffMax (tree x) i + d) :=
  payoffBox_bound x y hd (assessment_mem_payoffBox _ _ _)

/-- The graph is closed in the topology of the admissible model space. -/
theorem closed_graph :
    IsClosed {z : Point H × Valuation S | z.2 ∈ sveSet (tree z.1) z.1.2} := by
  have h (z : Point H × Valuation S) :
      z.2 ∈ sveSet (tree z.1) z.1.2 ↔ normalizedDrift (tree z.1) z.1.2 z.2 = 0 :=
    (normalizedDrift_eq_zero_iff _ _ _).symm
  simp_rw [h]
  exact isClosed_eq continuous_drift continuous_const

theorem upper :
    UpperHemicontinuous (fun x : Point H => sveSet (tree x) x.2) := by
  intro x
  refine upper_of_closed
    (isCompact_Icc (a := fun i => payoffMin (tree x) i - 1)
      (b := fun i => payoffMax (tree x) i + 1)) ?_ closed_graph
  have hc : Continuous (fun y : Point H => ‖y.1.payoff - x.1.payoff‖) :=
    (continuous_coords.fst.snd.sub continuous_const).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show ‖x.1.payoff - x.1.payoff‖ < 1 by simp))] with y hy
  intro v hv
  exact payoffBox_bound x y (le_of_lt hy) ((mem_sveSet_iff _ _ _).mp hv).1

end CQL.Regularity.Continuation
