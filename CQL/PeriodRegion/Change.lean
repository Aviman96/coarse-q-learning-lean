module

public import CQL.PeriodRegion.Increment
import Mathlib.Tactic.Abel

/-!
# Moving the point around which the increment is measured

A small change of center permits a single-valued logarithm of the
quotient on the whole compact arc. The endpoint correction vanishes
for a closed loop.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology
variable {γ : ℝ → ℂ} {a b c : ℝ} {y z : ℂ}

def ratio (γ : ℝ → ℂ) (y z : ℂ) (t : ℝ) : ℂ := (γ t - z) / (γ t - y)

theorem slit_near (hc : Continuous γ) (hn : ∀ t ∈ Icc a b, γ t ≠ y) :
    ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc a b, ratio γ y z t ∈ Complex.slitPlane := by
  let f (u : ℝ × ℂ) := ratio γ y u.2 u.1
  have he : Icc a b ×ˢ ({y} : Set ℂ) ⊆ interior (f ⁻¹' Complex.slitPlane) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change z = y at hz
    subst z
    have hm : γ t - y ≠ 0 := sub_ne_zero.mpr (hn t ht)
    have h : ContinuousAt f (t,y) :=
      ((hc.comp continuous_fst).sub continuous_snd).continuousAt.div
        ((hc.comp continuous_fst).sub continuous_const).continuousAt hm
    exact mem_interior_iff_mem_nhds.mpr
      (h (Complex.isOpen_slitPlane.mem_nhds (by simp [f,ratio,hm])))
  obtain ⟨u,v,_,hv,hu,hv',h⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior he
  filter_upwards [hv.mem_nhds (hv' (mem_singleton y))] with z hz
  exact fun t ht => interior_subset (s := f ⁻¹' Complex.slitPlane) (a := (t,z)) (h (show (t,z) ∈ u ×ˢ v from ⟨hu ht,hz⟩))

theorem inc_shift (hc : Continuous γ) (hab : a ≤ b) (hn : ∀ t ∈ Icc a b, γ t ≠ y) :
    ∀ᶠ z in 𝓝 y, inc γ a b z =
      inc γ a b y + (Complex.log (ratio γ y z b) - Complex.log (ratio γ y z a)) := by
  obtain ⟨L,hL⟩ := lift_interval hc hab hn
  filter_upwards [slit_near hc hn] with z hz
  have hr : ContinuousOn (ratio γ y z) (Icc a b) :=
    (hc.sub continuous_const).continuousOn.div (hc.sub continuous_const).continuousOn
      fun t ht => sub_ne_zero.mpr (hn t ht)
  have he : LogOn γ a b z (fun t => L t + Complex.log (ratio γ y z t)) := by
    refine ⟨hL.1.add (hr.clog hz),fun t ht => ?_⟩
    rw [Complex.exp_add,hL.2 t ht,Complex.exp_log (Complex.slitPlane_ne_zero (hz t ht))]
    rw [ratio,mul_div_cancel₀ _ (sub_ne_zero.mpr (hn t ht))]
  rw [he.increment hab,hL.increment hab]
  abel

theorem inc_constant (hc : Continuous γ) (hab : a ≤ b) (hn : ∀ t ∈ Icc a b, γ t ≠ y)
    (he : γ b = γ a) : ∀ᶠ z in 𝓝 y, inc γ a b z = inc γ a b y := by
  filter_upwards [inc_shift hc hab hn] with z hz
  simpa only [ratio,he,sub_self,add_zero] using hz

end CQL.PeriodRegion
