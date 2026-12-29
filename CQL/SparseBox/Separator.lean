module

public import CQL.Math.ReturnRectangle
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuation of zeros from one edge of a rectangle

Appendix B.1 of the December 24 manuscript, physical pages 66–67. A zero
set need not consist of arcs. It suffices to rule out a continuous function
separating the zeros on one edge from those on the other three edges.
-/

@[expose] public section
noncomputable section

open Set
namespace CQL.SparseBox
open PlanarReturn

/-- The compact set of zeros of a continuous scalar equation on a rectangle. -/
abbrev zeroSection (a b : ℝ) (X : Plane → ℝ) : Set Plane :=
  {z | z ∈ Icc (-a,-b) (a,b) ∧ X z = 0}

private theorem no_cutoff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {X : Plane → ℝ} (hX : ContinuousOn X (Icc (-a,-b) (a,b)))
    (u : C(Plane, ℝ)) (hu : ∀ z, 0 ≤ u z)
    (hu₀ : ∀ x ∈ Icc (-b) b, u (-a,x) = 0)
    (hu₁ : ∀ x ∈ Icc (-b) b, u (a,x) = 1)
    (hl : ∀ t ∈ Icc (-a) a, X (t,-b) ≤ 0 → u (t,-b) = 0)
    (hr : ∀ t ∈ Icc (-a) a, 0 ≤ X (t,b) → u (t,b) = 0)
    (hmid : ∀ z ∈ zeroSection a b X, u z = 0 ∨ u z = 1) : False := by
  let f (z : Plane) := 2 * u z - 1
  let g (z : Plane) := max (-f z) 0 * z.2 - u z * X z
  have hf : Continuous f := by unfold f; fun_prop
  have hg : ContinuousOn g (Icc (-a,-b) (a,b)) :=
    ((hf.neg.sup continuous_const).continuousOn.mul continuousOn_snd).sub
      (u.continuous.continuousOn.mul hX)
  have hlo (t : ℝ) (ht : t ∈ Icc (-a) a) : g (t,-b) < 0 := by
    rcases (hu (t,-b)).eq_or_lt with h|h
    · simpa [g, f, ← h] using hb
    · have hp : 0 < X (t,-b) := lt_of_not_ge (fun e => h.ne' (hl t ht e))
      exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
        (neg_nonpos.mpr hb.le)).trans_lt (mul_pos h hp))
  have hhi (t : ℝ) (ht : t ∈ Icc (-a) a) : 0 < g (t,b) := by
    rcases (hu (t,b)).eq_or_lt with h|h
    · simpa [g, f, ← h] using hb
    · have hn : X (t,b) < 0 := lt_of_not_ge (fun e => h.ne' (hr t ht e))
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg h hn).trans_le
        (mul_nonneg (le_max_right _ _) hb.le))
  obtain ⟨t,ht,x,hx,he,hg0⟩ := signed_rectangle (neg_le_self ha.le) (neg_le_self hb.le)
    hf.continuousOn hg (fun x hx => by simp [f, hu₀ x hx])
      (fun x hx => by norm_num [f, hu₁ x hx]) hlo hhi
  have hux : 2 * u (t,x) - 1 = 0 := he
  have hx0 : X (t,x) = 0 := by
    have hu0 : u (t,x) ≠ 0 := by linarith
    simpa [g, he, hu0] using hg0
  rcases hmid (t,x) ⟨⟨⟨ht.1,hx.1⟩,⟨ht.2,hx.2⟩⟩,hx0⟩ with e|e <;> linarith

/-- If the values at the two corners of the positive end have opposite signs,
a continuous observable on the zero set taking values above a level at this
end and below it on the other three sides must attain the level. -/
theorem zeroSection_intermediate {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {X : Plane → ℝ} (hX : ContinuousOn X (Icc (-a,-b) (a,b)))
    (hl : 0 < X (a,-b)) (hr : X (a,b) < 0)
    {w : zeroSection a b X → ℝ} (hw : Continuous w)
    {c : ℝ} (htop : ∀ z, z.val.1 = a → c < w z)
    (hrest : ∀ z, z.val.1 = -a ∨ z.val.2 = -b ∨ z.val.2 = b → w z < c) :
    ∃ z, w z = c := by
  by_contra! hne
  let Z := zeroSection a b X
  have hZ : IsClosed Z := hX.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (X := ℝ) (x := 0))
  let A := Subtype.val '' {z : Z | w z ≤ c}
  let B := Subtype.val '' {z : Z | c ≤ w z}
  have hA : IsClosed A := hZ.isClosedMap_subtype_val _ (isClosed_le hw continuous_const)
  have hB : IsClosed B := hZ.isClosedMap_subtype_val _ (isClosed_le continuous_const hw)
  let R := Icc (-a,-b) (a,b)
  let U : Set Plane := {z | z.1 = -a} ∪ ((R ∩ X ⁻¹' Iic 0) ∩ {z | z.2 = -b}) ∪
    ((R ∩ X ⁻¹' Ici 0) ∩ {z | z.2 = b})
  have hU : IsClosed U :=
    ((isClosed_eq continuous_fst continuous_const).union
      ((hX.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
        (isClosed_eq continuous_snd continuous_const))).union
          ((hX.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).inter
            (isClosed_eq continuous_snd continuous_const))
  have hd : Disjoint (A ∪ U) (B ∪ {z | z.1 = a}) := by
    refine disjoint_left.mpr ?_
    rintro z (hza|hzu) (hzb|hze)
    · obtain ⟨p,hp,rfl⟩ := hza
      obtain ⟨q,hq,hq'⟩ := hzb
      have ep : q = p := Subtype.ext hq'
      subst q
      exact hne p (le_antisymm hp hq)
    · obtain ⟨p,hp,rfl⟩ := hza
      exact (htop p hze).not_ge hp
    · obtain ⟨q,hq,rfl⟩ := hzb
      apply (hrest q _).not_ge hq
      rcases hzu with (h|h)|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.2)
      · exact Or.inr (Or.inr h.2)
    · change z.1 = a at hze
      rcases hzu with (h|h)|h
      · change z.1 = -a at h
        linarith
      · have hz : z = (a,-b) := Prod.ext hze h.2
        exact hl.not_ge (hz ▸ (show X z ≤ 0 from h.1.2))
      · have hz : z = (a,b) := Prod.ext hze h.2
        exact hr.not_ge (hz ▸ (show 0 ≤ X z from h.1.2))
  obtain ⟨u,h₀,h₁,hu⟩ := exists_continuous_zero_one_of_isClosed
    (hA.union hU) (hB.union (isClosed_eq continuous_fst continuous_const)) hd
  refine no_cutoff ha hb hX u (fun z => (hu z).1)
    (fun _ _ => h₀ (Or.inr (Or.inl (Or.inl rfl)))) (fun _ _ => h₁ (Or.inr rfl)) ?_ ?_ ?_
  · intro t ht hn
    exact h₀ (Or.inr (Or.inl (Or.inr
      ⟨⟨⟨⟨ht.1,le_rfl⟩,⟨ht.2,neg_le_self hb.le⟩⟩,hn⟩,rfl⟩)))
  · intro t ht hp
    exact h₀ (Or.inr (Or.inr
      ⟨⟨⟨⟨ht.1,neg_le_self hb.le⟩,⟨ht.2,le_rfl⟩⟩,hp⟩,rfl⟩))
  · intro z hz
    rcases le_total (w ⟨z,hz⟩) c with h|h
    · exact Or.inl (h₀ (Or.inl ⟨⟨z,hz⟩,h,rfl⟩))
    · exact Or.inr (h₁ (Or.inl ⟨⟨z,hz⟩,h,rfl⟩))

end CQL.SparseBox
