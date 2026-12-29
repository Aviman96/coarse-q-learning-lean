module

public import CQL.PeriodRegion.Oriented
public import Mathlib.Topology.Order.IntermediateValue

/-!
# One strict step toward a fixed point on the section

A return preserving both sides either moves a nonfixed point closer,
or has a preimage closer to the fixed point. Only the intermediate
value theorem on the small intervening interval is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology

theorem closer {P : ℝ → ℝ} {a r : ℝ} (ha : P a = a) (hn : P r ≠ r)
    (hs : (r < a → P r < a) ∧ (a < r → a < P r))
    (hc : ContinuousOn P (uIcc a r)) :
    ∃ s, dist s a < dist r a ∧ (P r = s ∨ P s = r) := by
  have he : a ≠ r := fun h => hn (h ▸ ha)
  rcases he.lt_or_gt with h | h
  · rcases hn.lt_or_gt with g | g
    · exact ⟨P r,by rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr (hs.2 h)),
        abs_of_pos (sub_pos.mpr h)]; exact sub_lt_sub_right g _,Or.inl rfl⟩
    rw [uIcc_of_le h.le] at hc
    obtain ⟨s,hs',hp⟩ := intermediate_value_Icc h.le hc (show r ∈ Icc (P a) (P r) from
      ⟨by rw [ha]; exact h.le,g.le⟩)
    have hsr : s < r := lt_of_le_of_ne hs'.2 (fun h => hn (h ▸ hp))
    refine ⟨s,?_,Or.inr hp⟩
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs'.1),
      abs_of_pos (sub_pos.mpr h)]
    exact sub_lt_sub_right hsr _
  · rcases hn.lt_or_gt with g | g
    · rw [uIcc_of_ge h.le] at hc
      obtain ⟨s,hs',hp⟩ := intermediate_value_Icc h.le hc (show r ∈ Icc (P r) (P a) from
        ⟨g.le,by rw [ha]; exact h.le⟩)
      have hrs : r < s := lt_of_le_of_ne hs'.1 (fun h => hn (h.symm ▸ hp))
      refine ⟨s,?_,Or.inr hp⟩
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs'.2),
        abs_of_neg (sub_neg.mpr h)]
      exact neg_lt_neg (sub_lt_sub_right hrs _)
    refine ⟨P r,?_,Or.inl rfl⟩
    rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr (hs.1 h)),
      abs_of_neg (sub_neg.mpr h)]
    exact neg_lt_neg (sub_lt_sub_right g _)

theorem local_interval {Q : ℝ → Prop} {a : ℝ} (h : ∀ᶠ t in 𝓝 a, Q t) :
    ∀ᶠ r in 𝓝 a, ∀ s ∈ uIcc a r, Q s := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp h
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro r hr s hs
  apply he
  rw [Real.dist_eq,abs_lt] at hr ⊢
  rcases mem_uIcc.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> constructor <;> linarith

end CQL.PeriodRegion
