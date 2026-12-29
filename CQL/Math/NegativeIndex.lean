module

public import CQL.Dynamics.LocalSpectrum
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Negative orientation forces a positive real eigenvalue

A monic real characteristic polynomial that is negative at zero must
cross zero to the right of the origin. No converse is asserted.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Polynomial Filter

theorem positive_real_zero {p : Polynomial ℝ} (hm : p.Monic) (h0 : p.eval 0 < 0) :
    ∃ r : ℝ, 0 < r ∧ p.eval r = 0 := by
  have hd : 0 < p.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    by_contra! h
    rw [eq_one_of_monic_natDegree_zero hm (Nat.eq_zero_of_le_zero h), eval_one] at h0
    exact one_pos.not_gt h0
  have ht := tendsto_atTop_of_leadingCoeff_nonneg hd (by rw [hm.leadingCoeff]; exact zero_le_one)
  obtain ⟨b, hb, hp⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (eventually_gt_atTop 0))).exists
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hb.le p.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.eval 0) (p.eval b) from ⟨h0.le, hp.le⟩)
  have hn : 0 ≠ r := fun e => h0.ne (e.symm ▸ he)
  exact ⟨r, lt_of_le_of_ne hr.1 hn, he⟩

theorem positive_real_root {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E) (hd : LinearMap.det (-L) < 0) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ complexCharacteristicRoots L := by
  have h0 : L.charpoly.eval 0 < 0 := by
    rw [LinearMap.eval_charpoly, map_zero, zero_sub]
    exact hd
  obtain ⟨r, hr, he⟩ := positive_real_zero (LinearMap.charpoly_monic _) h0
  refine ⟨r, hr, mem_aroots.mpr ⟨(LinearMap.charpoly_monic _).ne_zero, ?_⟩⟩
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, he, map_zero]

end CQL.Orientation
