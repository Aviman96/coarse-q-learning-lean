module

public import CQL.ProjectedCycles.Bounds
public import CQL.Dynamics.FrequencyFilter
import Mathlib.Tactic.Linarith

/-! # A strictly inward square and contraction of the two scalar filters -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
namespace Centered
variable {p : ℝ → ℝ × ℝ} {a r δ t : ℝ}

def box (δ : ℝ) := Icc δ (1-δ) ×ˢ Icc δ (1-δ)

theorem box_subset (hd : 0 < δ) : box δ ⊆ Square := by
  rintro _ ⟨⟨ha,hb⟩,hc,he⟩
  exact ⟨⟨hd.trans_le ha,hb.trans_lt (sub_lt_self _ hd)⟩,
    hd.trans_le hc,he.trans_lt (sub_lt_self _ hd)⟩

theorem inward (β : Sensitivity) (hq : q ∈ box (margin β)) :
    let F := planarDrift β q
    (q.1 = margin β → 0 < F.1) ∧ (q.1 = 1-margin β → F.1 < 0) ∧
    (q.2 = margin β → 0 < F.2) ∧ (q.2 = 1-margin β → F.2 < 0) := by
  have hd := (margin_bounds β).1
  obtain ⟨⟨hl,hu⟩,hl',hu'⟩ := targets β (box_subset hd hq)
  rw [← field,Θ.field]
  dsimp only [Prod.fst_sub,Prod.snd_sub]
  exact ⟨fun _ => by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩

theorem lower_filter {x f : ℝ → ℝ} (hd : 0 < δ) (hx : 0 < x 0)
    (hg : ∀ s ∈ Ici (0:ℝ), HasDerivWithinAt x (f s - x s) (Ici 0) s)
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ s ≥ (0:ℝ), 2 * δ ≤ f s) (ht : 0 ≤ t) :
    (δ ≤ x 0 → δ ≤ x t) ∧ (Real.exp (-t) ≤ 1/2 → δ ≤ x t) := by
  obtain ⟨h,h'⟩ := relaxation_lower_bounds (a := 0) (b := t) (c := 2 * δ)
    (x := x) (f := f) (fun u hu => (hg u hu.1).mono Icc_subset_Ici_self)
    (hc.mono Icc_subset_Ici_self) (fun u hu => hf u hu.1) (right_mem_Icc.mpr ht)
  rw [sub_zero] at h
  refine ⟨fun h₀ => (le_min h₀ (by linarith)).trans h',?_⟩
  intro he
  exact le_trans (by linarith [mul_nonneg (Real.exp_pos (-t)).le hx.le,
    mul_le_mul_of_nonneg_right he hd.le]) h

theorem scalar_filter {x f : ℝ → ℝ} (hd : 0 < δ) (hx : x 0 ∈ Ioo (0:ℝ) 1)
    (hg : ∀ s ∈ Ici (0:ℝ), HasDerivWithinAt x (f s - x s) (Ici 0) s)
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ s ≥ (0:ℝ), f s ∈ Icc (2*δ) (1-2*δ)) (ht : 0 ≤ t) :
    (x 0 ∈ Icc δ (1-δ) → x t ∈ Icc δ (1-δ)) ∧
    (Real.exp (-t) ≤ 1/2 → x t ∈ Icc δ (1-δ)) := by
  obtain ⟨hl,hl'⟩ := lower_filter hd hx.1 hg hc (fun s hs => (hf s hs).1) ht
  have hh (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (fun u => 1 - x u) ((1 - f s) - (1 - x s)) (Ici 0) s := by
    convert (hg s hs).const_sub 1 using 1
    ring
  obtain ⟨hu,hu'⟩ := lower_filter (x := fun s => 1 - x s) (f := fun s => 1 - f s) hd (sub_pos.mpr hx.2)
    hh (continuousOn_const.sub hc) (fun s hs => by linarith [(hf s hs).2]) ht
  exact ⟨fun hz => ⟨hl hz.1,by linarith [hu (by linarith [hz.2])]⟩,
    fun he => ⟨hl' he,by linarith [hu' he]⟩⟩

end Centered
end CQL.Cycling.Robust
