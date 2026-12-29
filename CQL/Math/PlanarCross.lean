module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A zero in a rectangle from vertical sign changes

An alternative to the index step at lines 6309–6318 of the 24 December
manuscript, p. 109. A unique first-component root on each vertical
section lets us compare the sign of the second component by connectedness.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace CQL.PlanarCross

/-- At a minimum of the position the derivative of the velocity is
nonnegative. Only differentiability of the velocity at zero is needed. -/
theorem acceleration_nonneg {x v : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t, HasDerivAt x (v t) t) (ha : HasDerivAt v a 0)
    (hm : ∀ t, x 0 ≤ x t) : 0 ≤ a := by
  have he : IsLocalMin x 0 := Eventually.of_forall hm
  have h0 := he.hasDerivAt_eq_zero (hd 0)
  by_contra! h
  obtain ⟨d,hd0,hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ha.tendsto_slope_zero_right.eventually_lt_const h)
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope x v hd0 hc.continuousOn (fun s _ => hd s)
  have hneg : t⁻¹ • (v (0+t) - v 0) < 0 := hle ht
  rw [h0, sub_zero, zero_add, ht', smul_eq_mul] at hneg
  exact hneg.not_ge (mul_nonneg (inv_nonneg.mpr ht.1.le)
    (div_nonneg (sub_nonneg.mpr (hm d)) (sub_nonneg.mpr hd0.le)))

variable {F : ℝ × ℝ → ℝ × ℝ} {a b c d : ℝ}

/-- The vertical nullcline crosses the other nullcline. The two
first-component signs may be attained at different heights depending
on the horizontal coordinate. No global root function is assumed. -/
theorem exists_zero
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d))
    (ha : ∀ x ∈ Icc a b, StrictAntiOn (fun y => (F (x,y)).1) (Icc c d))
    (hs : ∀ x ∈ Icc a b, (∃ y ∈ Icc c d, (F (x,y)).1 ≤ 0) ∧
      ∃ y ∈ Icc c d, 0 ≤ (F (x,y)).1)
    (hl : ∃ p ∈ Icc a b ×ˢ Icc c d, (F p).1 = 0 ∧ (F p).2 ≤ 0)
    (hr : ∃ p ∈ Icc a b ×ˢ Icc c d, (F p).1 = 0 ∧ 0 ≤ (F p).2) :
    ∃ p ∈ Icc a b ×ˢ Icc c d, F p = 0 := by
  let R := Icc a b ×ˢ Icc c d
  let A (J : Set ℝ) := Prod.fst '' (R ∩ F ⁻¹' ({0} ×ˢ J))
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have closed (J : Set ℝ) (hJ : IsClosed J) : IsClosed (A J) := by
    have hc : IsClosed (R ∩ F ⁻¹' ({0} ×ˢ J)) :=
      hF.preimage_isClosed_of_isClosed hR.isClosed (isClosed_singleton.prod hJ)
    exact ((hR.of_isClosed_subset hc inter_subset_left).image continuous_fst).isClosed
  have cover : Icc a b ⊆ A (Iic 0) ∪ A (Ici 0) := by
    intro x hx
    obtain ⟨⟨y,hy,h₁⟩,z,hz,h₂⟩ := hs x hx
    have hzy := ((ha x hx).le_iff_ge hy hz).mp (h₁.trans h₂)
    have hsub : Icc z y ⊆ Icc c d := Icc_subset_Icc hz.1 hy.2
    have hc : ContinuousOn (fun t => (F (x,t)).1) (Icc z y) :=
      hF.fst.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,hsub ht⟩)
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hzy hc (show (0:ℝ) ∈
      Icc (F (x,y)).1 (F (x,z)).1 from ⟨h₁,h₂⟩)
    rcases le_total (F (x,u)).2 0 with h | h
    · exact .inl ⟨(x,u), ⟨⟨hx,hsub hu⟩,he,h⟩,rfl⟩
    · exact .inr ⟨(x,u), ⟨⟨hx,hsub hu⟩,he,h⟩,rfl⟩
  obtain ⟨l,hL,h₁,h₂⟩ := hl
  obtain ⟨r,hR',h₃,h₄⟩ := hr
  obtain ⟨_,_,⟨⟨x,y⟩, ⟨⟨hx,hy⟩, hxy1,hxy2⟩,rfl⟩,⟨⟨x',z⟩, ⟨⟨_,hz⟩, hxz1,hxz2⟩,he⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (closed _ isClosed_Iic) (closed _ isClosed_Ici) cover
      ⟨l.1,hL.1,l,⟨hL,h₁,h₂⟩,rfl⟩ ⟨r.1,hR'.1,r,⟨hR',h₃,h₄⟩,rfl⟩
  change x' = x at he
  subst x'
  change (F (x,y)).1 = 0 at hxy1
  change (F (x,z)).1 = 0 at hxz1
  have hyz : y = z := (ha x hx).injOn hy hz (hxy1.trans hxz1.symm)
  subst z
  exact ⟨(x,y),⟨hx,hy⟩,Prod.ext hxy1 (le_antisymm hxy2 hxz2)⟩

end CQL.PlanarCross
