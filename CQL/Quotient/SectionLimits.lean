module

public import CQL.Quotient.Contacts
public import CQL.Quotient.Transversal
public import CQL.Math.CompactPathLimits
import Mathlib.Tactic.Linarith

/-!
# Each short transverse segment meets the omega-limit at most once

December 24, E.5, p. 102. For an injective orbit, two distinct interior
limit points on the same transverse segment would yield arbitrarily late
alternating contacts, contradicting the bound on the middle contact.
-/

@[expose] public section

noncomputable section

open Set Filter CQL.Persistence
open scoped Topology

namespace CQL.PlanarLimit.Transversal

variable {F : Plane → Plane} {p q q' : Plane} {K : Set Plane} {γ : ℝ → Plane}
    (S : Transversal F p)

/-- A limit point interior to the section gives actual late contacts
with arbitrarily accurate longitudinal coordinates. -/
theorem late_contact (hf : Continuous F) (hK : IsCompact K) (hγ : Solution K F γ)
    (hq : q ∈ realTimeLimits γ) (hs : S.InteriorHit q) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > M, S.InteriorHit (γ t) ∧ |(S.chart (γ t)).re - (S.chart q).re| < ε := by
  obtain ⟨U,hU,hcross⟩ := S.crossing hf hK hs hε
  obtain ⟨x,hx,hxq⟩ := hq
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hx.eventually (eventually_ge_atTop (1:ℝ))).and
    ((hx.eventually (eventually_ge_atTop (M+1))).and (hxq.eventually hU))).exists
  obtain ⟨s,hs',hh⟩ := hcross γ hγ (x n) h₁ h₃
  exact ⟨s,by linarith [hs'.1],hh⟩

private theorem peak_bound (hf : Continuous F) (hγ : Solution K F γ) (hi : InjOn γ (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h₁ : S.InteriorHit (γ a)) (h₂ : S.InteriorHit (γ b)) (h₃ : S.InteriorHit (γ c)) :
    (S.chart (γ b)).re ≤ max (S.chart (γ a)).re (S.chart (γ c)).re := by
  let v (t : ℝ) := S.L (F (γ (max t 0)))
  have he (t) (ht : 0 < t) : v t = S.L (F (γ t)) := by simp [v, max_eq_left ht.le]
  have hc : Continuous v :=
    S.L.continuous.comp (hf.comp (hγ.curve.continuousOn.comp_continuous
      (show Continuous (fun t : ℝ => max t 0) by fun_prop) (fun _ => le_max_right _ _)))
  refine contact_bound (γ := S.chart ∘ γ) (r := S.r) hc ?_ ?_ ?_ ha hab hbc
    ⟨h₁.1,h₁.2.le⟩ ⟨h₂.1,h₂.2.le⟩ ⟨h₃.1,h₃.2.le⟩
  · intro t ht
    rw [he t ht]
    exact (S.chart_deriv hγ ht.le).hasDerivAt (Ici_mem_nhds ht)
  · exact fun _ ht _ hu h => hi ht hu (S.chart_injective h)
  · intro t ht hh
    rw [he t ht]
    exact S.up (γ t) hh.1 hh.2

private theorem contact_le (hf : Continuous F) (hK : IsCompact K) (hγ : Solution K F γ)
    (hi : InjOn γ (Ioi 0)) (hq : q ∈ realTimeLimits γ) (hs : S.InteriorHit q)
    (hq' : q' ∈ realTimeLimits γ) (hs' : S.InteriorHit q') :
    (S.chart q').re ≤ (S.chart q).re := by
  by_contra! hbad
  let ε := ((S.chart q').re - (S.chart q).re) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  obtain ⟨a,ha,h₁,hx⟩ := S.late_contact hf hK hγ hq hs 0 hε
  obtain ⟨b,hb,h₂,hy⟩ := S.late_contact hf hK hγ hq' hs' a hε
  obtain ⟨c,hc,h₃,hz⟩ := S.late_contact hf hK hγ hq hs b hε
  have hx' := (abs_lt.mp hx).2
  have hy' := (abs_lt.mp hy).1
  have hz' := (abs_lt.mp hz).2
  apply (S.peak_bound hf hγ hi ha hb hc h₁ h₂ h₃).not_gt
  unfold ε at hx' hy' hz'
  exact max_lt (by linarith) (by linarith)

theorem unique_hit (hf : Continuous F) (hK : IsCompact K) (hγ : Solution K F γ)
    (hi : InjOn γ (Ioi 0)) (hp : p ∈ realTimeLimits γ)
    (hq : q ∈ realTimeLimits γ) (hs : S.InteriorHit q) : q = p := by
  apply S.chart_injective
  exact Complex.ext (le_antisymm (S.contact_le hf hK hγ hi hp S.center hq hs)
    (S.contact_le hf hK hγ hi hq hs hp S.center)) (hs.1.trans S.center.1.symm)

end CQL.PlanarLimit.Transversal
