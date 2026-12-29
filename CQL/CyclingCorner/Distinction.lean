module

public import CQL.CyclingCorner.Interior
import Mathlib.Tactic.Linarith

/-! # The two fixed points determine different physical equilibria -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal


theorem different (hp : FixedIn θ β r p) (hr : r < 1/4)
    (hq : InteriorAt θ β q) :
    p ≠ q ∧ θ.values p ≠ θ.values q := by
  have hn : ‖p‖ < r/2 := by simpa [mem_ball,dist_zero_right] using hp.inside
  have hs : p.1 < r/2 := (le_abs_self _).trans_lt ((norm_fst_le p).trans_lt hn)
  have he : p ≠ q := by
    rintro rfl
    linarith [hq.inside.1.1]
  refine ⟨he,fun h => he ?_⟩
  exact hp.fixed.symm.trans ((congrArg (shares β) h).trans hq.fixed)

structure Coexist (θ : Θ) (β : Sensitivity) (r δ : ℝ) (p q : ℝ × ℝ) : Prop where
  small : SmallOn θ β r δ
  corner : FixedIn θ β r p
  stable : StableAt θ β p
  size : ‖p‖ ≤ Real.exp (-(β*δ))
  interior : InteriorAt θ β q
  separated : p ≠ q ∧ θ.values p ≠ θ.values q
  visits : ∀ i, 0 < propensity θ.tree β (θ.values p) i ∧
    0 < propensity θ.tree β (θ.values q) i

theorem Coexist.not_unique {δ : ℝ} (h : Coexist θ β r δ p q) :
    ¬ ∃! V, IsSVE θ.tree β V := by
  rintro ⟨V,_,he⟩
  exact h.separated.2 ((he _ h.stable.1).trans (he _ h.interior.unstable.equilibrium).symm)

theorem coexistence :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η ∈ Ioo (0:ℝ) ε,
      ∃ (r δ : ℝ) (p q : Sensitivity → ℝ × ℝ) (m : ℝ × ℝ),
        0 < r ∧ r < 1/4 ∧ 0 < δ ∧ Matched (-η,0) m ∧
        Tendsto p atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 m) ∧
        ∀ᶠ β in atTop, Coexist (table (-η)) β r δ (p β) (q β) := by
  obtain ⟨P,ε,b,_,hε,_,hP⟩ := interior_branch
  refine ⟨ε,hε,?_⟩
  intro η hη
  obtain ⟨⟨_,hm⟩,hq,hi⟩ := hP (-η) (by simpa [abs_of_pos hη.1] using hη.2)
  obtain ⟨r,δ,hr,hr',hd,p,hp,hc⟩ := corner_branch hη.1
  refine ⟨r,δ,p,_,_,hr,hr',hd,hm,hp,hq,?_⟩
  filter_upwards [hc,eventually_ge_atTop b] with β hh hβ
  obtain ⟨hs,hf,ht,hn⟩ := hh
  have hm' := (hi β hβ).2
  exact ⟨hs,hf,ht,hn,hm',different hf hr' hm',
    fun i => ⟨propensity_pos _ _ _ i,propensity_pos _ _ _ i⟩⟩

end Figure
end CQL.Cycling.Robust
