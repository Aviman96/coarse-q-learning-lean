module

public import CQL.Dynamics.TwoClassGap
import CQL.Prominence.Trees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Historical sufficient statistics for Appendix C.4, physical p. 68.
With only one possible competitive menu, the selected reward mass is affine in
the class's selection probability, even when some singleton masses are zero. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The competitive payoff uses the existing zero extension when the full menu is absent. -/
def binaryBase (T : ReducedTree S) (i : S) : ℝ := payoff0 T Finset.univ i

def binaryOffset (T : ReducedTree S) (i : S) : ℝ :=
  mass0 T {i} * (payoff0 T {i} i - binaryBase T i)

def binaryResidual (T : ReducedTree S) (z : Valuation S × Valuation S) (i : S) : ℝ :=
  z.2 i * (z.1 i - binaryBase T i) - binaryOffset T i

namespace TwoClasses
variable (h : TwoClasses S) (T : ReducedTree S) (β : Sensitivity)

theorem univ_eq_pair : (Finset.univ : Finset S) = {h.first,h.second} := by
  ext i
  simp [h.covers i]

include h in
private theorem singleton_or_univ {ω : Finset S} {i : S} (hi : i ∈ ω) : ω = {i} ∨ ω = Finset.univ := by
  by_cases hall : h.first ∈ ω ∧ h.second ∈ ω
  · right
    apply Finset.eq_univ_of_forall
    intro j
    rcases h.covers j with rfl | rfl <;> simp [hall]
  · left
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      rcases h.covers i with rfl | rfl <;> rcases h.covers j with rfl | rfl <;> tauto
    · rintro rfl; exact hi

include h in
/-- `R_i = b_i Λ_i + d_i`, including missing singleton and binary menus. -/
theorem affine_rewardMass (v : Valuation S) (i : S) :
    rewardMass T β v i = propensity T β v i * binaryBase T i + binaryOffset T i := by
  apply sub_eq_iff_eq_add'.mp
  rw [Prominence.rewardMass_rows, Prominence.propensity_rows, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ ω : Finset S, if ω = {i} then binaryOffset T i else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases he : ω = {i}
      · subst ω; simp [binaryOffset,mul_sub]
      · rw [ite_eq_right he]
        by_cases hi : i ∈ ω
        · rw [(h.singleton_or_univ hi).resolve_left he]
          dsimp [binaryBase]; ring
        · simp [logit_of_notMem _ _ hi]
    _ = binaryOffset T i := by simp

include h in
/-- The discrepancy between true sufficient statistics and the affine plane has
unit decay from every admissible historical start. -/
theorem residual_formula {z : ℝ → Valuation S × Valuation S} (hz : IsJointTrajectoryOn T β z (Ici 0))
    (i : S) {t : ℝ} (ht : 0 ≤ t) : binaryResidual T (z t) i = Real.exp (-t) * binaryResidual T (z 0) i := by
  let e (u : ℝ) := binaryResidual T (z u) i
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivWithinAt e (0 - e u) (Icc 0 t) u := by
    obtain ⟨hv,hx⟩ := jointTrajectory_deriv_coords hz.2 hu.1 i
    apply (((hx.mul (hv.sub_const (binaryBase T i))).sub_const (binaryOffset T i)).mono Icc_subset_Ici_self).congr_deriv
    have ha := (assessment_mul_propensity T β (z u).1 i).trans (h.affine_rewardMass T β (z u).1 i)
    dsimp [e,binaryResidual]
    field_simp [((hz.1 hu.1).2.1 i).ne']
    linear_combination ha
  simpa [e] using relaxation_integral_eq (f := fun _ => 0) hd continuousOn_const (t := t) ⟨ht,le_rfl⟩

include h in
theorem residual_tendsto {z : ℝ → Valuation S × Valuation S} (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    Tendsto (fun t => binaryResidual T (z t)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine (show Tendsto (fun t : ℝ => Real.exp (-t)*binaryResidual T (z 0) i) atTop (𝓝 0) by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (binaryResidual T (z 0) i)).congr' ?_
  exact (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (h.residual_formula T β hz i ht).symm

def frequenciesAt (r : ℝ) (i : S) : ℝ := if i = h.first then r else 1-r

theorem frequencies_eq {x : Valuation S} (hx : x ∈ positiveSimplex S) : x = h.frequenciesAt (x h.first) := by
  have hs := hx.2
  rw [h.univ_eq_pair] at hs
  simp [h.distinct] at hs
  funext i
  rcases h.covers i with rfl | rfl
  · simp [frequenciesAt]
  · simp [frequenciesAt,h.distinct.symm]; linarith

theorem freq_mem_interval {x : Valuation S} (hx : x ∈ positiveSimplex S) : x h.first ∈ Ioo 0 1 := by
  have e := congrFun (h.frequencies_eq hx) h.second
  simp only [frequenciesAt,ite_eq_right h.distinct.symm] at e
  exact ⟨hx.1 _,by linarith [hx.1 h.second]⟩

def valuationAt (e : Valuation S) (r : ℝ) (i : S) : ℝ :=
  binaryBase T i + (binaryOffset T i + e i) / h.frequenciesAt r i

theorem valuation_eq {z : Valuation S × Valuation S} (hz : z.2 ∈ positiveSimplex S) :
    z.1 = h.valuationAt T (binaryResidual T z) (z.2 h.first) := by
  funext i
  rw [valuationAt, ← h.frequencies_eq hz, binaryResidual]
  field_simp [(hz.1 i).ne']
  ring

/-- A zero of the reduced historical-frequency field corresponds to a genuine
SVE with precisely this first-class selection frequency. -/
theorem equilibrium_of_frequency_fixed {r : ℝ} (hr : r ∈ Ioo 0 1)
    (he : propensity T β (h.valuationAt T 0 r) h.first = r) :
    IsSVE T β (h.valuationAt T 0 r) := by
  let v := h.valuationAt T 0 r
  have hx : propensity T β v = h.frequenciesAt r := by
    have e := h.frequencies_eq (propensity_mem_positiveSimplex T β v)
    exact e.trans (congrArg h.frequenciesAt he)
  funext i
  apply mul_right_cancel₀ (propensity_pos T β v i).ne'
  change h.valuationAt T 0 r i * propensity T β v i = assessment T β v i * propensity T β v i
  rw [assessment_mul_propensity,h.affine_rewardMass,hx,valuationAt]
  have hp : h.frequenciesAt r i ≠ 0 := by
    by_cases hi : i = h.first <;> simp [frequenciesAt,hi,hr.1.ne',ne_of_gt (sub_pos.mpr hr.2)]
  simp only [Pi.zero_apply, add_zero]
  field_simp [hp]

end TwoClasses
end CQL
