module

public import CQL.Math.ReturnArc
public import CQL.Math.ScaledFlow

/-!
# Small-parameter periodic orbits from corrected radial drift

This is a finite-window existence result. It does not impose
simplicity of cycles, analytic dependence of a return map, or uniqueness
of the solution of the return equations.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Filter Metric CQL.Persistence
open scoped Topology

theorem small_cycle {a b R ω : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < R)
    (hω : 0 < ω) {F : ℝ → Plane → Plane}
    (hf : ∀ s, ContDiff ℝ 1 (F s))
    (hc : ∀ x, ContinuousAt (fun p : Plane × ℝ => F p.2 p.1) (x,0))
    (he : F 0 = spin ω)
    {W L : ℝ → Plane → ℝ} (hw : ∀ s, Continuous (W s))
    (hin : ∀ᶠ s in 𝓝 (0:ℝ), InjOn (fun r => W s (r,0)) (Ioo 0 R))
    (hd : ∀ s > 0, Along (F s) (W s) (L s) s)
    (hl : ∀ x, ContinuousAt (fun p : Plane × ℝ => L p.2 p.1) (x,0))
    (h₁ : ∀ x, sqrad x = a^2 → L 0 x < 0)
    (h₂ : ∀ x, sqrad x = b^2 → 0 < L 0 x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Cycle (F s) := by
  obtain ⟨c,d,hc',hcd,hlo,hhi,hr⟩ := window_angles hω
  obtain ⟨G,Φ,hg,heq,hΦ,hconv⟩ := window ((ha.trans_le hab).trans hb) hf hc
  have hmatch : EqOn (G 0) (spin ω) (closedBall 0 R) := he ▸ heq 0
  let u (s : ℝ) (p : Plane) := Φ s p.2 (p.1,0)
  have ht : ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ), ∀ p ∈ Icc (a,0) (b,d),
      dist (u s p) (turn ω p.1 p.2) < ε := by
    intro ε hε
    filter_upwards [hconv d (hc'.trans hcd) ε hε] with s h p hp
    have hpos := ha.trans_le hp.1.1
    have hR := hp.2.1.trans hb.le
    have hm : (p.1,(0:ℝ)) ∈ closedBall (0:Plane) (R+1) := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hpos,
        norm_zero,max_eq_left hpos.le]
      exact hR.trans (le_add_of_nonneg_right zero_le_one)
    rw [← turn_agree (hg 0) hmatch (hΦ 0) hpos.le hR hp.1.2]
    exact h _ ⟨hp.1.2,hp.2.2⟩ _ hm
  have hsign := sign_transfer ha hb hlo hhi hr hl h₁ h₂ (u := u) ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hin,
    mem_nhdsWithin_of_mem_nhds hsign] with s hs hi ht'
  exact return_arc ha hab hb hc' hcd.le hs (hg s) (heq s) (hΦ s) (hw s) hi (hd s hs) ht'

end CQL.PlanarReturn
