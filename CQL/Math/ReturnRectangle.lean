module

public import FixedPoint.Brouwer.KKM

/-!
# Simultaneous solution of two signed equations on a rectangle

The two coordinates will be an initial radius and a return time.
December Appendix I, physical pp. 149–150.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set

abbrev Plane := ℝ × ℝ

private theorem fixed_sign {a b x u : ℝ} (h : x ∈ Icc a b)
    (lo : x = a → u < 0) (hi : x = b → 0 < u)
    (he : max a (min b (x - u)) = x) : u = 0 := by
  rcases h with ⟨hl,hr⟩
  rcases hl.eq_or_lt with h'|h'
  · have hn := lo h'.symm
    have hu : x < b := hr.lt_of_ne (by intro h; linarith [hi h])
    exact ((lt_max_of_lt_right (lt_min hu (by linarith : x < x-u))).ne he.symm).elim
  rcases hr.eq_or_lt with h''|h''
  · have hp := hi h''
    exact ((max_lt h' (lt_of_le_of_lt (min_le_right b _) (by linarith : x-u < x))).ne he).elim
  have hm := max_def a (min b (x-u))
  rw [hm, min_def] at he
  split_ifs at he <;> linarith

/-- Two continuous scalar functions signed on the respective opposite
faces have a simultaneous zero. No monotonicity assumption is needed. -/
theorem signed_rectangle {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d)
    {f g : Plane → ℝ}
    (hf : ContinuousOn f (Icc (a,c) (b,d))) (hg : ContinuousOn g (Icc (a,c) (b,d)))
    (f₁ : ∀ t ∈ Icc c d, f (a,t) < 0) (f₂ : ∀ t ∈ Icc c d, 0 < f (b,t))
    (g₁ : ∀ r ∈ Icc a b, g (r,c) < 0) (g₂ : ∀ r ∈ Icc a b, 0 < g (r,d)) :
    ∃ r ∈ Icc a b, ∃ t ∈ Icc c d, f (r,t) = 0 ∧ g (r,t) = 0 := by
  let R : Set Plane := Icc (a,c) (b,d)
  let F (z : Plane) := (max a (min b (z.1 - f z)), max c (min d (z.2 - g z)))
  have hm : MapsTo F R R := fun _ _ =>
    ⟨⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨max_le ha (min_le_left _ _), max_le hc (min_le_left _ _)⟩⟩
  have hF : ContinuousOn F R :=
    (continuousOn_const.sup (continuousOn_const.inf (continuousOn_fst.sub hf))).prodMk
      (continuousOn_const.sup (continuousOn_const.inf (continuousOn_snd.sub hg)))
  have cv : Convex ℝ R := by
    rw [show R = Icc a b ×ˢ Icc c d from (Icc_prod_Icc _ _ _ _).symm]
    exact (convex_Icc a b).prod (convex_Icc c d)
  obtain ⟨⟨r,t⟩,hp,he⟩ := Brouwer.KKM.exists_fixedPoint
    cv isCompact_Icc (nonempty_Icc.mpr ⟨ha,hc⟩) hm hF
  have hr : r ∈ Icc a b := ⟨hp.1.1,hp.2.1⟩
  have ht : t ∈ Icc c d := ⟨hp.1.2,hp.2.2⟩
  refine ⟨r,hr,t,ht,fixed_sign hr ?_ ?_ (congrArg Prod.fst he),
    fixed_sign ht ?_ ?_ (congrArg Prod.snd he)⟩
  · rintro rfl; exact f₁ t ht
  · rintro rfl; exact f₂ t ht
  · rintro rfl; exact g₁ r hr
  · rintro rfl; exact g₂ r hr

end CQL.PlanarReturn
