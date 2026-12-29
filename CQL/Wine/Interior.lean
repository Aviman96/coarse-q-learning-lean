module

public import CQL.Wine.Calculus
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interior limits and scalar existence

A sequence of interior equilibrium shares with an interior limit forces
the limiting valuation gap to vanish. A common compact interval away
from the endpoints then suffices for convergence on an entire branch.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

theorem interior_gap {z x : ℝ} {β : ℕ → Sensitivity} {q : ℕ → ℝ}
    (hb : Tendsto β atTop atTop) (hr : ∀ᶠ n in atTop, Root z (β n) (q n))
    (hq : Tendsto q atTop (𝓝 x)) (hx : x ∈ Ioo (0 : ℝ) 1) : gap z x = 0 := by
  have hc := (gap_derivative z (Ioo_subset_Icc_self hx)).continuousAt.tendsto.comp hq
  have ht := NNReal.tendsto_coe_atTop.mpr hb
  have he : (fun n => Real.sigmoid (β n * gap z (q n))) =ᶠ[atTop] q := hr
  rcases lt_trichotomy (gap z x) 0 with h | h | h
  · have hzero := Real.tendsto_sigmoid_atBot.comp (ht.atTop_mul_neg h hc)
    exact (hx.1.ne (tendsto_nhds_unique (hzero.congr' he) hq)).elim
  · exact h
  · have hone := Real.tendsto_sigmoid_atTop.comp (ht.atTop_mul_pos h hc)
    exact (hx.2.ne (tendsto_nhds_unique hq (hone.congr' he))).elim

theorem interior_limit {z x : ℝ} {q : Sensitivity → ℝ}
    (hr : ∀ᶠ β in atTop, Root z β (q β))
    (hm : ∀ᶠ β in atTop, q β ∈ Icc (1/4 : ℝ) (3/4))
    (hu : ∀ r ∈ Icc (0 : ℝ) 1, gap z r = 0 → r = x) :
    Tendsto q atTop (𝓝 x) := by
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨r, hrange, φ, hφ, hq⟩ :=
    isCompact_Icc.tendsto_subseq' (x := q ∘ b) (hb.eventually hm).frequently
  have hint : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
  have hc := hb.comp hφ.tendsto_atTop
  have hz := interior_gap hc (hc.eventually hr) hq hint
  rw [hu r (Ioo_subset_Icc_self hint) hz] at hq
  exact ⟨φ, hq⟩

theorem low_interior_limit {x : ℝ} {β : ℕ → Sensitivity} {v : ℕ → Valuation Label}
    (hb : Tendsto β atTop atTop) (he : ∀ n, IsSVE (tree 0) (β n) (v n))
    (hq : Tendsto (fun n => share (β n) (v n)) atTop (𝓝 x)) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x = mixedShare ∧ Tendsto v atTop (𝓝 (fun _ => 1 - 1 / Real.sqrt 3)) := by
  have h := interior_gap hb (Eventually.of_forall fun n => root_of_sve (he n)) hq hx
  have e := (low_gap_zero (Ioo_subset_Icc_self hx)).2.mp h
  have hv := (means_continuous 0 (Ioo_subset_Icc_self hx)).tendsto.comp hq
  rw [e, low_mixed_means] at hv
  exact ⟨e, hv.congr fun n => ((sve_iff _ _ _).mp (he n)).symm⟩

/-- An equation with finite values at both endpoints. -/
def residual (z : ℝ) (β : Sensitivity) (q : ℝ) : ℝ := Real.sigmoid (β * gap z q) - q

theorem residual_continuous (z : ℝ) (β : Sensitivity) :
    ContinuousOn (residual z β) (Icc 0 1) := by
  intro x hx
  have h := (gap_derivative z hx).const_mul (β : ℝ)
  exact (((Real.hasDerivAt_sigmoid _).comp x h).sub
    (hasDerivAt_id' x)).continuousAt.continuousWithinAt

theorem root_iff (z : ℝ) (β : Sensitivity) (q : ℝ) : Root z β q ↔ residual z β q = 0 :=
  sub_eq_zero.symm

theorem residual_zero (z : ℝ) (β : Sensitivity) : 0 < residual z β 0 :=
  sub_pos.mpr (Real.sigmoid_pos _)

theorem residual_one (z : ℝ) (β : Sensitivity) : residual z β 1 < 0 :=
  sub_neg.mpr (Real.sigmoid_lt_one _)

theorem root_between {z a b : ℝ} {β : Sensitivity}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : (0 < residual z β a ∧ residual z β b < 0) ∨
      (residual z β a < 0 ∧ 0 < residual z β b)) :
    ∃ q ∈ Ioo a b, Root z β q := by
  have hc := (residual_continuous z β).mono (Icc_subset_Icc ha hb)
  have he : (0:ℝ) ∈ residual z β '' Icc a b := by
    rcases hs with h | h
    · exact intermediate_value_Icc' hab hc ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hab hc ⟨h.1.le,h.2.le⟩
  obtain ⟨q, hq, hz⟩ := he
  refine ⟨q, ⟨hq.1.lt_of_ne ?_, hq.2.lt_of_ne ?_⟩, (root_iff _ _ _).2 hz⟩
  · rintro rfl
    rcases hs with h | h <;> linarith
  · rintro rfl
    rcases hs with h | h <;> linarith

end CQL.Wine
