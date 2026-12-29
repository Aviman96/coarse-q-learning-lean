module

public import CQL.PeriodRegion.Jump

/-!
# Distinct transverse sides of a loop

Constancy on a connected set follows from continuity of the increment
and discreteness of each exponential fiber. This also distinguishes
the two small intervals without first assuming a Jordan separation.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology
variable {γ : ℝ → ℂ} {a b c : ℝ} {y z : ℂ}

theorem exp_inc (hc : Continuous γ) (hab : a ≤ b) (he : γ b = γ a)
    (hn : ∀ t ∈ Icc a b, γ t ≠ y) : Complex.exp (inc γ a b y) = 1 := by
  obtain ⟨L,hL⟩ := lift_interval hc hab hn
  rw [hL.increment hab,Complex.exp_sub,hL.2 b (right_mem_Icc.mpr hab),
    hL.2 a (left_mem_Icc.mpr hab),he,div_self (sub_ne_zero.mpr (hn _ (left_mem_Icc.mpr hab)))]

theorem same {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X} {u v : X}
    (hc : Continuous γ) (hab : a ≤ b) (he : γ b = γ a)
    (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hn : ∀ x ∈ s, ∀ t ∈ Icc a b, γ t ≠ f x) (hu : u ∈ s) (hv : v ∈ s) :
    inc γ a b (f u) = inc γ a b (f v) := by
  have hp : ContinuousOn (fun x => inc γ a b (f x)) s := fun x hx =>
    (continuous_inc hc hab (hn x hx)).comp_continuousWithinAt (hf x hx)
  apply Complex.isCoveringMap_exp.constOn_of_comp hs hp _ hu hv
  intro i hi j hj
  apply Subtype.ext
  change Complex.exp (inc γ a b (f i)) = Complex.exp (inc γ a b (f j))
  rw [exp_inc hc hab he (hn i hi),exp_inc hc hab he (hn j hj)]

namespace Crossing
variable (h : Crossing γ a b c)
include h

theorem avoids_near : ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 → ∀ t ∈ Icc a c, γ t ≠ (r:ℂ) := by
  filter_upwards [h.far] with r hr
  intro hn t ht
  rcases le_total t b with he | he
  · exact h.missed hn ⟨ht.1,he⟩
  · exact hr _ ⟨he,ht.2⟩

theorem sides : ∃ L R : ℂ, L ≠ R ∧
    (∀ᶠ r : ℝ in 𝓝[<] 0, inc γ a c r = L) ∧
    (∀ᶠ r : ℝ in 𝓝[>] 0, inc γ a c r = R) := by
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff.mp h.avoids_near
  let L := inc γ a c ((-δ/2 : ℝ) : ℂ)
  let R := inc γ a c ((δ/2 : ℝ) : ℂ)
  have hac := (h.left.trans h.right).le.trans h.order
  have hl : ∀ᶠ r : ℝ in 𝓝[<] 0, inc γ a c r = L := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with r hr
    refine same h.continuous hac h.closed isPreconnected_Ioo
      Complex.continuous_ofReal.continuousOn ?_ hr ?_
    · intro x hx
      exact ha (by rw [Real.dist_eq,sub_zero,abs_of_neg hx.2]; linarith [hx.1]) hx.2.ne
    · constructor <;> linarith
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, inc γ a c r = R := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    refine same h.continuous hac h.closed isPreconnected_Ioo
      Complex.continuous_ofReal.continuousOn ?_ hr ?_
    · intro x hx
      exact ha (by rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]; exact hx.2) hx.1.ne'
    · constructor <;> linarith
  refine ⟨L,R,?_,hl,hr⟩
  have e := tendsto_nhds_unique h.left_limit
    (tendsto_const_nhds.congr' (EventuallyEq.symm hl))
  have f := tendsto_nhds_unique h.right_limit
    (tendsto_const_nhds.congr' (EventuallyEq.symm hr))
  exact fun g => h.different (congrArg Complex.im (e.trans (g.trans f.symm)))

end Crossing
end CQL.PeriodRegion
