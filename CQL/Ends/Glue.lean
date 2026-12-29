module

public import CQL.Ends.Curve
import Mathlib.Tactic.Linarith

/-!
# Attaching high sections to a compact arc

Use sensitivity as the parameter outside the compact part. The
sublevel bound gives a proper curve, even if the height on the
compact arc reverses direction many times.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set
variable {X : Type*} [TopologicalSpace X] {G : Set X}
    {f g : ℝ → X} {h : X → ℝ} {c r : ℝ}

structure HeightGraph (G : Set X) (h : X → ℝ) (c : ℝ) (g : ℝ → X) : Prop where
  cont : ContinuousOn g (Ici c)
  maps : MapsTo g (Ici c) G
  height : ∀ t ≥ c, h (g t) = t

theorem ArcIn.attach (hf : ArcIn G f r) (hg : HeightGraph G h c g)
    (hj : f r = g c) (hle : ∀ t ∈ Icc 0 r, h (f t) ≤ c) :
    ∃ p, ProperCurve G (Ici 0) p h ∧ p 0 = f 0 ∧
      ∀ t ≥ 0, h (p t) ≤ c ∨ ∃ u > c, p t = g u := by
  let u (t : ℝ) := c + (t - r)
  let p (t : ℝ) := if t ≤ r then f t else g (u t)
  have hc : Continuous u := continuous_const.add (continuous_id.sub continuous_const)
  have hm : MapsTo u (Ici r) (Ici c) := fun _ ht => le_add_of_nonneg_right (sub_nonneg.mpr ht)
  have hl : EqOn p f (Icc 0 r) := fun _ ht => ite_eq_left ht.2
  have hr : EqOn p (g ∘ u) (Ici r) := by
    intro t ht
    rcases (show r ≤ t from ht).eq_or_lt with he | hlt
    · subst t
      simp [p,u,hj]
    exact ite_eq_right hlt.not_ge
  have hatt {t : ℝ} (ht : ¬ t ≤ r) : c < u t :=
    lt_add_of_pos_right _ (sub_pos.mpr (lt_of_not_ge ht))
  have hs {t : ℝ} (ht : ¬ t ≤ r) : h (g (u t)) = u t := hg.height _ (hatt ht).le
  have hdis {s t : ℝ} (hs' : s ∈ Icc 0 r) (ht : ¬ t ≤ r) : f s ≠ g (u t) := by
    intro he
    have := hle s hs'
    rw [he,hs ht] at this
    exact (hatt ht).not_ge this
  refine ⟨p,⟨?_,?_,?_,?_⟩,hl (left_mem_Icc.mpr hf.nonneg),?_⟩
  · rw [← Icc_union_Ici_eq_Ici hf.nonneg]
    exact (hf.cont.congr hl).union_of_isClosed ((hg.cont.comp hc.continuousOn hm).congr hr)
      isClosed_Icc isClosed_Ici
  · intro s hs' t ht' he
    unfold p at he
    split_ifs at he with h₁ h₂ h₂
    · exact hf.inj ⟨hs',h₁⟩ ⟨ht',h₂⟩ he
    · exact (hdis ⟨hs',h₁⟩ h₂ he).elim
    · exact (hdis ⟨ht',h₂⟩ h₁ he.symm).elim
    have he' : u s = u t := (hs h₁).symm.trans ((congrArg h he).trans (hs h₂))
    unfold u at he'
    linarith
  · intro t ht
    unfold p
    split_ifs with h'
    · exact hf.maps ⟨ht,h'⟩
    exact hg.maps (hatt h').le
  · intro b
    refine ⟨max r (b - c + r),fun t ht ht' => ?_⟩
    refine ⟨(neg_nonpos.mpr (hf.nonneg.trans (le_max_left _ _))).trans ht,?_⟩
    by_cases htr : t ≤ r
    · exact htr.trans (le_max_left _ _)
    rw [show p t = g (u t) from ite_eq_right htr,hs htr] at ht'
    exact le_trans (by unfold u at ht'; linarith : t ≤ b - c + r) (le_max_right _ _)
  · intro t ht
    by_cases htr : t ≤ r
    · exact Or.inl (by rw [hl ⟨ht,htr⟩]; exact hle _ ⟨ht,htr⟩)
    exact Or.inr ⟨u t,hatt htr,ite_eq_right htr⟩

theorem ProperCurve.prepend (hf : ProperCurve G (Ici 0) f h) (hg : HeightGraph G h c g)
    (hj : f 0 = g c) (hdis : ∀ u > c, ∀ t ≥ 0, g u ≠ f t) :
    ∃ p, ProperCurve G univ p h ∧ p 0 = f 0 := by
  let u (t : ℝ) := c - t
  let p (t : ℝ) := if t < 0 then g (u t) else f t
  have hc : Continuous u := continuous_const.sub continuous_id
  have hm : MapsTo u (Iic 0) (Ici c) := fun _ ht => (le_sub_self_iff c).mpr ht
  have hr : EqOn p f (Ici 0) := fun _ ht => ite_eq_right (not_lt.mpr ht)
  have hl : EqOn p (g ∘ u) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with he | hlt
    · subst t
      simp [p,u,hj]
    exact ite_eq_left hlt
  have hatt {t : ℝ} (ht : t < 0) : c < u t := by unfold u; linarith
  have hs {t : ℝ} (ht : t < 0) : h (g (u t)) = u t := hg.height _ (hatt ht).le
  refine ⟨p,⟨?_,?_,?_,?_⟩,hr (mem_Ici.mpr le_rfl)⟩
  · rw [← Iic_union_Ici (a := (0:ℝ))]
    exact ((hg.cont.comp hc.continuousOn hm).congr hl).union_of_isClosed (hf.cont.congr hr)
      isClosed_Iic isClosed_Ici
  · intro s _ t _ he
    unfold p at he
    split_ifs at he with h₁ h₂ h₂
    · exact sub_right_inj.mp ((hs h₁).symm.trans ((congrArg h he).trans (hs h₂)))
    · exact (hdis _ (hatt h₁) _ (le_of_not_gt h₂) he).elim
    · exact (hdis _ (hatt h₂) _ (le_of_not_gt h₁) he.symm).elim
    exact hf.inj (le_of_not_gt h₁) (le_of_not_gt h₂) he
  · intro t _
    unfold p
    split_ifs with ht
    · exact hg.maps (hatt ht).le
    exact hf.maps (le_of_not_gt ht)
  · intro b
    obtain ⟨d,hd⟩ := hf.bound b
    let m := max (max 0 d) (b - c)
    have h₀ : 0 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
    have h₁ : d ≤ m := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨m,fun t _ ht => ?_⟩
    by_cases hn : t < 0
    · rw [show p t = g (u t) from ite_eq_left hn,hs hn] at ht
      have h₂ : b - c ≤ m := le_max_right _ _
      exact ⟨by unfold u at ht; linarith,hn.le.trans h₀⟩
    rw [hr (le_of_not_gt hn)] at ht
    exact Icc_subset_Icc (neg_le_neg h₁) h₁ (hd _ (le_of_not_gt hn) ht)

end CQL.Ends
