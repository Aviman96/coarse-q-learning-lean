module

public import CQL.PeriodRegion.Boundary
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Orient a transverse crossing by the derivative

A traversal begins just before the section hit. Its last part stops
strictly before the next return. Only the base-point derivative and
the absence of intermediate visits to the base point are used.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology

theorem signs {f : ℝ → ℝ} (he : f 0 = 0) (hd : HasDerivAt f 1 0) :
    (∀ᶠ t in 𝓝[<] 0, f t < 0) ∧ (∀ᶠ t in 𝓝[>] 0, 0 < f t) := by
  constructor
  · filter_upwards [hd.tendsto_slope_zero_left.eventually_const_lt zero_lt_one,
      self_mem_nhdsWithin] with t ht hs
    rw [zero_add,he,sub_zero,smul_eq_mul] at ht
    exact lt_of_not_ge fun hn =>
      ht.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt hs)) hn)
  · filter_upwards [hd.tendsto_slope_zero_right.eventually_const_lt zero_lt_one,
      self_mem_nhdsWithin] with t ht hs
    rw [zero_add,he,sub_zero,smul_eq_mul] at ht
    exact lt_of_not_ge fun hn =>
      ht.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hs)) hn)

theorem crossing_exists {γ : ℝ → ℂ} {p : ℝ} (hc : Continuous γ)
    (ht : 0 < p) (hp : Function.Periodic γ p)
    (hz : γ 0 = 0) (hd : HasDerivAt (fun t => (γ t).im) 1 0)
    (hn : ∀ t ∈ Ioo 0 p, γ t ≠ 0) :
    ∃ a b, Crossing γ a b (a+p) := by
  obtain ⟨hl,hr⟩ := signs (f := fun t => (γ t).im) (by simp [hz]) hd
  obtain ⟨l,hln,hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨r,hrp,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hln (neg_lt_zero.mpr ht))
  obtain ⟨b,hb,hb'⟩ := exists_between
    (lt_min hrp (show 0 < a+p by linarith [(max_lt_iff.mp ha).2]))
  refine ⟨a,b,hc,ha',hb,(lt_min_iff.mp hb').2.le,hz,hp a,?_,?_,?_⟩
  · exact fun _ h => hl ⟨(max_lt_iff.mp ha).1.trans_le h.1,h.2⟩
  · exact fun _ h => hr ⟨h.1,h.2.trans_lt (lt_min_iff.mp hb').1⟩
  · exact fun t h => hn t ⟨hb.trans_le h.1,h.2.trans_lt (by linarith)⟩

end CQL.PeriodRegion
