module

public import CQL.Equilibrium.Derivatives
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Forward valuation bounds

Appendix A, Lemma A.2, lines 163–188 (PDF pp. 48–49).
The scalar comparison argument applies to both the normalized and joint fields.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The smallest coordinate box containing the initial valuation and the payoff box. -/
def valuationTrappingBox (T : ReducedTree S) (v₀ : Valuation S) : Set (Valuation S) :=
  Icc (fun s => min (v₀ s) (payoffMin T s)) (fun s => max (v₀ s) (payoffMax T s))

theorem mem_valuationTrappingBox (T : ReducedTree S) (v₀ : Valuation S) :
    v₀ ∈ valuationTrappingBox T v₀ :=
  ⟨fun _ => min_le_left _ _, fun _ => le_max_left _ _⟩

theorem isCompact_valuationTrappingBox (T : ReducedTree S) (v₀ : Valuation S) :
    IsCompact (valuationTrappingBox T v₀) := isCompact_Icc

/-- The approximation by strictly exterior constant barriers also covers a collapsed interval. -/
private theorem le_upper_of_relaxation {a b U : ℝ} {u target rate : ℝ → ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (rate t * (target t - u t)) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, 0 < rate t) (hU : ∀ t ∈ Icc a b, target t ≤ U)
    (ha : u a ≤ U) {t : ℝ} (ht : t ∈ Icc a b) : u t ≤ U := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply image_le_of_deriv_right_lt_deriv_boundary (HasDerivWithinAt.continuousOn hu)
    (fun x hx => (hu x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
    (B := fun _ => U + ε) (ha.trans (by linarith))
    (fun x => hasDerivAt_const x (U + ε)) _ ht
  intro x hx hcontact
  apply mul_neg_of_pos_of_neg (hr x (Ico_subset_Icc_self hx))
  have := hU x (Ico_subset_Icc_self hx)
  change u x = U + ε at hcontact
  linarith

theorem mem_Icc_of_relaxation {a b L U : ℝ} {u target rate : ℝ → ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (rate t * (target t - u t)) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, 0 < rate t)
    (hLU : ∀ t ∈ Icc a b, target t ∈ Icc L U) (ha : u a ∈ Icc L U) :
    MapsTo u (Icc a b) (Icc L U) := by
  intro t ht
  refine ⟨neg_le_neg_iff.mp ?_, le_upper_of_relaxation hu hr (fun x hx => (hLU x hx).2) ha.2 ht⟩
  apply le_upper_of_relaxation (u := fun x => -u x) (target := fun x => -target x)
    (rate := rate) _ hr (fun x hx => neg_le_neg (hLU x hx).1) (neg_le_neg ha.1) ht
  intro x hx
  convert (hu x hx).neg using 1
  ring

/-- Both field projections are derivatives of the corresponding coordinates at every
point of the time set, including each endpoint. -/
theorem jointTrajectory_deriv_coords {T : ReducedTree S} {β : Sensitivity}
    {z : ℝ → Valuation S × Valuation S} {I : Set ℝ}
    (hz : IsIntegralCurveOn z (fun _ => jointDrift T β) I) {t : ℝ} (ht : t ∈ I) (s : S) :
    HasDerivWithinAt (fun u => (z u).1 s)
      (propensity T β (z t).1 s / (z t).2 s * (assessment T β (z t).1 s - (z t).1 s)) I t ∧
    HasDerivWithinAt (fun u => (z u).2 s) (propensity T β (z t).1 s - (z t).2 s) I t := by
  have hd := hz t ht
  exact ⟨hasDerivWithinAt_pi.mp (hasFDerivAt_fst.comp_hasDerivWithinAt t hd) s,
    hasDerivWithinAt_pi.mp (hasFDerivAt_snd.comp_hasDerivWithinAt t hd) s⟩

private theorem valuation_mem_box_of_relaxation {T : ReducedTree S} {β : Sensitivity}
    {a b : ℝ} {v : ℝ → Valuation S} {rate : ℝ → Valuation S}
    (hv : ∀ t ∈ Icc a b, ∀ s, HasDerivWithinAt (fun u => v u s)
      (rate t s * (assessment T β (v t) s - v t s)) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ∀ s, 0 < rate t s) :
    MapsTo v (Icc a b) (valuationTrappingBox T (v a)) := by
  intro t ht
  have hcoord (s : S) : v t s ∈ Icc (min (v a s) (payoffMin T s)) (max (v a s) (payoffMax T s)) := by
    apply mem_Icc_of_relaxation (fun x hx => hv x hx s) (fun x hx => hr x hx s) _
      ⟨min_le_left _ _, le_max_left _ _⟩ ht
    intro x _
    have h := assessment_mem_payoffBox T β (v x)
    exact ⟨(min_le_right _ _).trans (h.1 s), (h.2 s).trans (le_max_right _ _)⟩
  exact ⟨fun s => (hcoord s).1, fun s => (hcoord s).2⟩

/-- A.2.p2 for the normalized valuation dynamics. -/
theorem IsNormalizedTrajectoryOn.mapsTo_valuationTrappingBox {T : ReducedTree S} {β : Sensitivity}
    {a b : ℝ} {v : ℝ → Valuation S} (hv : IsNormalizedTrajectoryOn T β v (Icc a b)) :
    MapsTo v (Icc a b) (valuationTrappingBox T (v a)) := by
  apply valuation_mem_box_of_relaxation (β := β) (rate := fun _ _ => 1) _ (fun _ _ _ => one_pos)
  intro t ht s
  rw [one_mul]
  exact hasDerivWithinAt_pi.mp (hv t ht) s

/-- A.2.p2 for the asynchronous joint dynamics, with its actual positive rate. -/
theorem IsJointTrajectoryOn.mapsTo_valuationTrappingBox {T : ReducedTree S} {β : Sensitivity}
    {a b : ℝ} {z : ℝ → Valuation S × Valuation S} (hz : IsJointTrajectoryOn T β z (Icc a b)) :
    MapsTo (fun t => (z t).1) (Icc a b) (valuationTrappingBox T (z a).1) :=
  valuation_mem_box_of_relaxation (fun _ ht s => (jointTrajectory_deriv_coords hz.2 ht s).1)
    (fun t ht s => div_pos (propensity_pos T β (z t).1 s) ((hz.1 ht).2.1 s))

end CQL
