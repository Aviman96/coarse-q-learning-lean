module

public import CQL.Saddle.LocalCount

/-!
# The two neighboring equilibria

There is one common lower count on the entire local branch pair.
Both matrices are hyperbolic there. Their positive-real-part
multiplicities at each of the two equilibria agree, and the counts
at the two equilibria differ by exactly one.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
variable {β : Sensitivity} {v : Valuation S}

def Neighbors (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  ∃ (J : ℝ) (k : ℕ), J ≠ 0 ∧ ∀ W ∈ 𝓝 v, ∃ U ∈ 𝓝 v, U ⊆ W ∧ ∀ᶠ b : Sensitivity in 𝓝 β,
    (J * ((b:ℝ) - (β:ℝ)) < 0 → U ∩ sveSet T b = ∅) ∧
    (0 < J * ((b:ℝ) - (β:ℝ)) →
      ∃ u w, u ≠ w ∧ U ∩ sveSet T b = {u,w} ∧
        orientationDet T b u < 0 ∧ 0 < orientationDet T b w ∧
        ((HasCount T b u k ∧ HasCount T b w (k+1)) ∨
         (HasCount T b u (k+1) ∧ HasCount T b w k)))

theorem neighboring (hp : PairAt T β v)
    (h : SimpleCenter (complexCharacteristicRoots (normalizedJacobian T β v))) :
    Neighbors T β v := by
  obtain ⟨J,hJ,hp⟩ := hp
  obtain ⟨c,k,hc,h⟩ := local_count h
  obtain ⟨V,hV,B,hB,hVB⟩ := mem_nhds_prod_iff.mp h
  refine ⟨J,k,hJ,?_⟩
  intro W hW
  obtain ⟨U,hU,hUV,h'⟩ := hp (W ∩ V) (inter_mem hW hV)
  refine ⟨U,hU,hUV.trans inter_subset_left,?_⟩
  filter_upwards [h',hB] with b hb hb'
  refine ⟨hb.1,fun hs => ?_⟩
  obtain ⟨u,w,hne,he,hu,hw⟩ := hb.2 hs
  have hu' : u ∈ U ∩ sveSet T b := by rw [he]; simp
  have hw' : w ∈ U ∩ sveSet T b := by rw [he]; simp
  have hcu := hVB (show (u,b) ∈ V ×ˢ B from ⟨(hUV hu'.1).2,hb'⟩) hu.ne
  have hcw := hVB (show (w,b) ∈ V ×ˢ B from ⟨(hUV hw'.1).2,hb'⟩) hw.ne'
  refine ⟨u,w,hne,he,hu,hw,?_⟩
  rcases hc.lt_or_gt with hc | hc
  · right
    simpa only [ite_eq_left (mul_pos_of_neg_of_neg hc hu),
      ite_eq_right (mul_neg_of_neg_of_pos hc hw).not_gt,Nat.add_zero] using And.intro hcu hcw
  · left
    simpa only [ite_eq_right (mul_neg_of_pos_of_neg hc hu).not_gt,
      ite_eq_left (mul_pos hc hw),Nat.add_zero] using And.intro hcu hcw

end CQL.Saddle
