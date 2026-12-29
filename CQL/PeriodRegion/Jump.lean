module

public import CQL.PeriodRegion.Crossing

/-!
# Jump of the logarithmic increment

The complement of the small crossing arc contributes continuously.
Its value cancels in the comparison of the two one-sided limits.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology
variable {γ : ℝ → ℂ} {a b c : ℝ} {y z : ℂ}

theorem left_log {u : ℂ} (h : u.im ≠ 0) :
    Tendsto (fun r : ℝ => Complex.log (u - r)) (𝓝 0) (𝓝 (Complex.log u)) := by
  have he : u - ((0 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    simpa using Complex.mem_slitPlane_iff.mpr (Or.inr h)
  simpa using ((continuous_const.sub Complex.continuous_ofReal).continuousAt.clog he).tendsto

theorem right_log {u : ℂ} (h : u.im ≠ 0) :
    Tendsto (fun r : ℝ => Complex.log (-(u - r))) (𝓝 0) (𝓝 (Complex.log (-u))) := by
  have he : -(u - ((0 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
    simp [Complex.mem_slitPlane_iff,h]
  simpa using ((continuous_const.sub Complex.continuous_ofReal).neg.continuousAt.clog he).tendsto

namespace Crossing
variable (h : Crossing γ a b c)
include h

theorem far : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc b c, γ t ≠ (r:ℂ) := by
  have hc : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [hc.eventually (slit_near h.continuous h.avoids)] with r hr
  intro t ht he
  have hn := Complex.slitPlane_ne_zero (hr t ht)
  exact hn (by simp [ratio,he])

theorem split_near : ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 →
    inc γ a c r = inc γ a b r + inc γ b c r := by
  filter_upwards [h.far] with r hr
  intro hn
  refine inc_split h.continuous (h.left.trans h.right).le h.order ?_
  intro t ht
  rcases le_total t b with he | he
  · exact h.missed hn ⟨ht.1,he⟩
  · exact hr _ ⟨he,ht.2⟩

theorem far_limit : Tendsto (fun r : ℝ => inc γ b c r) (𝓝 0) (𝓝 (inc γ b c 0)) := by
  have hc : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  exact (continuous_inc h.continuous h.order h.avoids).tendsto.comp hc


theorem left_limit : Tendsto (fun r : ℝ => inc γ a c r) (𝓝[<] 0)
    (𝓝 (Complex.log (γ b) - Complex.log (γ a) + inc γ b c 0)) := by
  have ha := h.down a (left_mem_Ico.mpr h.left)
  have hb := h.up b (right_mem_Ioc.mpr h.right)
  have hl := ((left_log hb.ne').sub (left_log ha.ne)).add h.far_limit
  apply (hl.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h.split_near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hs
  have hr' : r < 0 := hs
  rw [hr hr'.ne,h.left_change hr']

theorem right_limit : Tendsto (fun r : ℝ => inc γ a c r) (𝓝[>] 0)
    (𝓝 (Complex.log (-γ b) - Complex.log (-γ a) + inc γ b c 0)) := by
  have ha := h.down a (left_mem_Ico.mpr h.left)
  have hb := h.up b (right_mem_Ioc.mpr h.right)
  have hl := ((right_log hb.ne').sub (right_log ha.ne)).add h.far_limit
  apply (hl.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h.split_near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hs
  have hr' : 0 < r := hs
  rw [hr hr'.ne',h.right_change hr']

end Crossing
end CQL.PeriodRegion
