module

public import CQL.AnalyticFlow.FirstReturn
public import CQL.AnalyticFlow.Displacement
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Scalar first returns on a transverse line

In the plane a nonzero velocity permits a horizontal or vertical local
section. From any positive return we obtain a genuine analytic first return
to a small piece of that line. Its displacement has the local alternatives
used in December E.6, lines 5835–5842. No isolation of a periodic orbit or
classification of limit sets follows from these alternatives alone.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {F : E → E} {x : E} {t : ℝ} {g : E → ℝ}

/-- Every point of a nonconstant periodic solution is regular and gives
a return in the original time variable. -/
theorem periodic_return_data (hF : AnalyticOnNhd ℝ F D) {γ : ℝ → E}
    (hm : range γ ⊆ D) (hd : IsIntegralCurveOn γ (fun _ => F) univ)
    (hp : Function.Periodic γ t) (hn : ∃ a b, γ a ≠ γ b) (s : ℝ) :
    Reaches D F (γ s) t (γ s) ∧ F (γ s) ≠ 0 := by
  have hr (r : ℝ) : Reaches D F (γ s) (r - s) (γ r) :=
    reaches_of_curve (fun u _ => hm (mem_range_self u)) (hd.mono (subset_univ _))
  constructor
  · have hh := hr (s + t)
    rw [show s + t - s = t by ring, hp s] at hh
    exact hh
  · intro hz
    have hc (r : ℝ) : γ r = γ s := by
      apply (hr r).unique hF
      refine ⟨fun _ => γ s, rfl, rfl, fun _ _ => hm (mem_range_self s), ?_⟩
      intro u _
      exact ((hasDerivAt_const u (γ s)).congr_deriv hz.symm).hasDerivWithinAt
    obtain ⟨a, b, hab⟩ := hn
    exact hab ((hc a).trans (hc b).symm)

/-- Passage to a scalar coordinate on an analytic transversal. The time
assumed in the input may be any positive return time. The resulting time
at the base point is the least positive visit to that point. -/
theorem analytic_scalar_return (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t x) (ht : 0 < t) (hg : AnalyticAt ℝ g x)
    (hne : fderiv ℝ g x (F x) ≠ 0) {L : ℝ → E} {k : E → ℝ} {a : ℝ}
    (hi : AnalyticAt ℝ L a) (hk : AnalyticAt ℝ k x) (hx : L a = x)
    (hleft : Function.LeftInverse k L) (hgraph : ∀ᶠ z in 𝓝 x, g z = 0 ↔ z ∈ range L) :
    ∃ (τ P : ℝ → ℝ) (W : Set E), IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧
      τ a ∈ Ioc 0 t ∧ P a = a ∧ AnalyticAt ℝ τ a ∧ AnalyticAt ℝ P a ∧
      AnalyticAt ℝ (fun r => P r - r) a ∧ DisplacementAlternative P a ∧
      ∀ᶠ r in 𝓝 a, L r ∈ W ∧ 0 < τ r ∧ L (P r) ∈ W ∧
        Reaches D F (L r) (τ r) (L (P r)) ∧
        ∀ s ∈ Ioo 0 (τ r), flow D F (L r, s) ∉ W ∩ range L := by
  have hz : g x = 0 := hgraph.self_of_nhds.mpr ⟨a, hx⟩
  obtain ⟨b, hb, hr, hmin⟩ := least_return hD hF h ht hg hz hne
  obtain ⟨σ, U, hu, hxu, hs, hσ, ha, he, hc, hw⟩ :=
    analytic_first_return hD hF hr hb.1 hmin hg hz hne
  obtain ⟨B, hB, ho, hxb⟩ := eventually_nhds_iff.mp hgraph
  let W := U ∩ B
  have hwo : IsOpen W := hu.inter ho
  have hxw : x ∈ W := ⟨hxu, hxb⟩
  let τ := σ ∘ L
  let H (r : ℝ) := flow D F (L r, τ r)
  let P := k ∘ H
  have hτ : τ a = b := by simp [τ, hx, hσ]
  have hH : H a = x := by simp [H, τ, hx, he]
  have hP : P a = a := by rw [show P a = k (H a) from rfl, hH, ← hx, hleft a]
  have hHa : AnalyticAt ℝ H a := hc.comp_of_eq hi hx
  have hPa : AnalyticAt ℝ P a := hk.comp_of_eq hHa hH
  refine ⟨τ, P, W, hwo, hxw, inter_subset_left.trans hs, hτ.symm ▸ hb, hP,
    ha.comp_of_eq hi hx, hPa, hPa.fun_sub analyticAt_id, displacement_alternative hPa, ?_⟩
  have htL : Tendsto L (𝓝 a) (𝓝 x) := hx ▸ hi.continuousAt.tendsto
  have htH : Tendsto H (𝓝 a) (𝓝 x) := hH ▸ hHa.continuousAt.tendsto
  filter_upwards [htL.eventually hw, htL (hwo.mem_nhds hxw), htH (hwo.mem_nhds hxw)]
    with r hh hl hm
  obtain ⟨hp, hre, _, hz', hno⟩ := hh
  have hm' : H r ∈ W := hm
  have hl' : L r ∈ W := hl
  have heq : L (P r) = H r := by
    obtain ⟨q, hq⟩ := (hB (H r) hm'.2).mp hz'
    change L (k (H r)) = H r
    rw [← hq, hleft q]
  rw [heq]
  refine ⟨hl', hp, hm', hre, ?_⟩
  intro s hst hmem
  exact hno ((hB _ hl'.2).mpr ⟨r, rfl⟩) s hst hmem.1.1 ((hB _ hmem.1.2).mpr hmem.2)

/-- A horizontal or vertical affine coordinate line through the point with
nonzero velocity in the normal coordinate. -/
def TransverseAxis (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (L : ℝ → ℝ × ℝ) (a : ℝ) : Prop :=
  (L = (fun r => (r, x.2)) ∧ a = x.1 ∧ (F x).2 ≠ 0) ∨
  (L = (fun r => (x.1, r)) ∧ a = x.2 ∧ (F x).1 ≠ 0)

/-- At every regular point of a periodic solution of an analytic planar
field there is an analytic scalar first return on a local transverse axis.
The return point represents a real solution in the original open domain,
and all earlier positive visits to the localized section are excluded. -/
theorem planar_first_return {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Reaches D F x t x) (ht : 0 < t) (hne : F x ≠ 0) :
    ∃ (L : ℝ → ℝ × ℝ) (a : ℝ) (τ P : ℝ → ℝ) (W : Set (ℝ × ℝ)),
      TransverseAxis F x L a ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧
      τ a ∈ Ioc 0 t ∧ P a = a ∧ AnalyticAt ℝ τ a ∧ AnalyticAt ℝ P a ∧
      AnalyticAt ℝ (fun r => P r - r) a ∧ DisplacementAlternative P a ∧
      ∀ᶠ r in 𝓝 a, L r ∈ W ∧ 0 < τ r ∧ L (P r) ∈ W ∧
        Reaches D F (L r) (τ r) (L (P r)) ∧
        ∀ s ∈ Ioo 0 (τ r), flow D F (L r, s) ∉ W ∩ range L := by
  by_cases h₂ : (F x).2 ≠ 0
  · let L (r : ℝ) := (r, x.2)
    let g (z : ℝ × ℝ) := z.2 - x.2
    have hg : AnalyticAt ℝ g x := analyticAt_snd.fun_sub analyticAt_const
    have hd : fderiv ℝ g x = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (hasFDerivAt_snd.sub_const x.2).fderiv
    have hr : ∀ᶠ z in 𝓝 x, g z = 0 ↔ z ∈ range L := by
      refine Eventually.of_forall fun z => ⟨fun hz => ⟨z.1, ?_⟩, ?_⟩
      · exact Prod.ext rfl (sub_eq_zero.mp hz).symm
      · rintro ⟨r, rfl⟩
        exact sub_self _
    obtain ⟨τ, P, W, hw⟩ := analytic_scalar_return hD hF h ht hg
      (by rw [hd]; exact h₂) (L := L) (a := x.1) (k := Prod.fst)
      (analyticAt_id.prod analyticAt_const) analyticAt_fst rfl (fun _ => rfl) hr
    exact ⟨L, x.1, τ, P, W, Or.inl ⟨rfl, rfl, h₂⟩, hw⟩
  · have h₁ : (F x).1 ≠ 0 := fun h₁ => hne (Prod.ext h₁ (not_not.mp h₂))
    let L (r : ℝ) := (x.1, r)
    let g (z : ℝ × ℝ) := z.1 - x.1
    have hg : AnalyticAt ℝ g x := analyticAt_fst.fun_sub analyticAt_const
    have hd : fderiv ℝ g x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_fst.sub_const x.1).fderiv
    have hr : ∀ᶠ z in 𝓝 x, g z = 0 ↔ z ∈ range L := by
      refine Eventually.of_forall fun z => ⟨fun hz => ⟨z.2, ?_⟩, ?_⟩
      · exact Prod.ext (sub_eq_zero.mp hz).symm rfl
      · rintro ⟨r, rfl⟩
        exact sub_self _
    obtain ⟨τ, P, W, hw⟩ := analytic_scalar_return hD hF h ht hg
      (by rw [hd]; exact h₁) (L := L) (a := x.2) (k := Prod.snd)
      (analyticAt_const.prod analyticAt_id) analyticAt_snd rfl (fun _ => rfl) hr
    exact ⟨L, x.2, τ, P, W, Or.inr ⟨rfl, rfl, h₁⟩, hw⟩

end CQL.AnalyticFlow
