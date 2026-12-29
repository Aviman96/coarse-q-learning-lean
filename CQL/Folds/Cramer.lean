module

public import CQL.Folds.CramerAnalytic
public import CQL.Folds.CramerLinear
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# An analytic fold chart with the state determinant as coordinate

General support for December B.1, lines 2993–3003. At a singular zero of a
one-parameter residual, assume adjoining its state determinant gives regular
equations. In those coordinates the derivative of the last component of the
solution curve is the parameter divided by the full Jacobian determinant.
-/

@[expose] public section
noncomputable section

namespace CQL.Folds

open Filter Function Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local inverse of the augmented map and its restriction to the last axis.
The open sets in `neighborhoods` give the precise domain and range of a
bijection onto all nearby zeros. -/
structure IsCramerChart (H : E × ℝ → E) (p : E × ℝ)
    (g : E × ℝ → E × ℝ) (x : ℝ → E × ℝ) : Prop where
  inverse_analytic : AnalyticAt ℝ g 0
  inverse_zero : g 0 = p
  left_inverse : ∀ᶠ y in 𝓝 p, g (foldMap H y) = y
  right_inverse : ∀ᶠ z in 𝓝 0, foldMap H (g z) = z
  curve : ∀ t, x t = g (0, t)
  analytic : AnalyticAt ℝ x 0
  at_zero : x 0 = p
  equations : ∀ᶠ t in 𝓝 0, H (x t) = 0 ∧ stateDet H (x t) = t
  recover : ∀ᶠ y in 𝓝 p, H y = 0 → x (stateDet H y) = y
  neighborhoods : ∃ U V, IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
    BijOn x V (U ∩ {y | H y = 0}) ∧ InvOn (stateDet H) x V (U ∩ {y | H y = 0})
  tangent_ne : ∀ᶠ t in 𝓝 0, deriv x t ≠ 0
  jacobian_ne : ∀ᶠ t in 𝓝 0, foldJacobian H (x t) ≠ 0
  parameter_derivative : ∀ᶠ t in 𝓝 0,
    HasDerivAt (fun s => (x s).2) (t / foldJacobian H (x t)) t
  first : HasDerivAt (fun t => (x t).2) 0 0
  deriv_zero : deriv (fun t => (x t).2) 0 = 0
  second : HasDerivAt (deriv (fun t => (x t).2)) (1 / foldJacobian H p) 0
  iterated : iteratedDeriv 2 (fun t => (x t).2) 0 = 1 / foldJacobian H p
  nondegenerate : iteratedDeriv 2 (fun t => (x t).2) 0 ≠ 0

variable {H : E × ℝ → E} {p : E × ℝ} {x : ℝ → E × ℝ}

private theorem chart_neighborhoods (hx : Tendsto x (𝓝 0) (𝓝 p))
    (hD : AnalyticAt ℝ (stateDet H) p) (hd : stateDet H p = 0)
    (he : ∀ᶠ t in 𝓝 0, H (x t) = 0 ∧ stateDet H (x t) = t)
    (hr : ∀ᶠ y in 𝓝 p, H y = 0 → x (stateDet H y) = y) :
    ∃ U V, IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      BijOn x V (U ∩ {y | H y = 0}) ∧ InvOn (stateDet H) x V (U ∩ {y | H y = 0}) := by
  obtain ⟨W, hw, ow, hp⟩ := mem_nhds_iff.mp (hr.and hD.eventually_continuousAt)
  obtain ⟨V, hv, ov, h0⟩ := mem_nhds_iff.mp (he.and (hx (ow.mem_nhds hp)))
  let U := W ∩ stateDet H ⁻¹' V
  have ou : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    exact inter_mem (ow.mem_nhds hy.1) ((hw hy.1).2.preimage_mem_nhds (ov.mem_nhds hy.2))
  have hu : p ∈ U := ⟨hp, show stateDet H p ∈ V by rwa [hd]⟩
  have inv : InvOn (stateDet H) x V (U ∩ {y | H y = 0}) :=
    ⟨fun _ ht => (hv ht).1.2, fun _ hy => (hw hy.1.1).1 hy.2⟩
  refine ⟨U, V, ou, hu, ov, h0, inv.bijOn ?_ (fun _ hy => hy.1.2), inv⟩
  intro t ht
  obtain ⟨⟨heq, ht'⟩, hW⟩ := hv ht
  exact ⟨⟨hW, show stateDet H (x t) ∈ V by rwa [ht']⟩, heq⟩

private theorem second_at_zero {β J : ℝ → ℝ} (hJ : AnalyticAt ℝ J 0) (hn : J 0 ≠ 0)
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt β (t / J t) t) :
    HasDerivAt (deriv β) (1 / J 0) 0 := by
  have eq : deriv β =ᶠ[𝓝 0] fun t => t * (J t)⁻¹ :=
    h.mono fun t ht => ht.deriv.trans (div_eq_mul_inv t (J t))
  have hm := (hasDerivAt_id' (0 : ℝ)).mul (hJ.inv hn).differentiableAt.hasDerivAt
  simpa only [one_mul, zero_mul, add_zero, one_div] using! hm.congr_of_eventuallyEq eq

variable [FiniteDimensional ℝ E]

private theorem chart_derivative {t : ℝ} (hH : AnalyticAt ℝ H (x t))
    (hx : DifferentiableAt ℝ x t) (he : ∀ᶠ u in 𝓝 t, foldMap H (x u) = (0, u))
    (hn : foldJacobian H (x t) ≠ 0) :
    deriv x t ≠ 0 ∧ HasDerivAt (fun s => (x s).2) (t / foldJacobian H (x t)) t := by
  have dΦ := (analyticAt_foldMap hH).differentiableAt.hasFDerivAt
  have axis : HasDerivAt (fun u : ℝ => ((0 : E), u)) (0, 1) t :=
    (hasDerivAt_const t (0 : E)).prodMk (hasDerivAt_id' t)
  have heq : foldMap H ∘ x =ᶠ[𝓝 t] fun u => (0, u) := he
  have hw : fderiv ℝ (foldMap H) (x t) (deriv x t) = (0, 1) :=
    (dΦ.comp_hasDerivAt t hx.hasDerivAt).unique (axis.congr_of_eventuallyEq heq)
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, map_zero] at hw
    exact zero_ne_one (show (0 : ℝ) = 1 from congrArg Prod.snd hw)
  have ha (v : E) :
      (fderiv ℝ (foldMap H) (x t) (v, 0)).1 = fderiv ℝ H (x t) (v, 0) :=
    DFunLike.congr_fun (dΦ.fst.unique hH.differentiableAt.hasFDerivAt) (v, 0)
  have hdet : foldJacobian H (x t) * (deriv x t).2 = stateDet H (x t) :=
    det_mul_snd (fderiv ℝ (foldMap H) (x t)).toLinearMap
      ((fderiv ℝ H (x t)).toLinearMap.comp (LinearMap.inl ℝ E ℝ)) (deriv x t) ha hw
  have hval : (deriv x t).2 = t / foldJacobian H (x t) := by
    rw [eq_div_iff hn, mul_comm, hdet]
    exact congrArg Prod.snd he.self_of_nhds
  rw [← hval]
  exact hasFDerivAt_snd.comp_hasDerivAt t hx.hasDerivAt

/-- At a singular zero where adjoining the state determinant gives an
invertible derivative, the determinant is a local coordinate on the zero
curve and the parameter has a nondegenerate critical point. -/
theorem exists_cramer_chart (hH : AnalyticAt ℝ H p) (h0 : H p = 0)
    (hd : stateDet H p = 0) (hi : Injective (fderiv ℝ (foldMap H) p)) :
    ∃ g x, IsCramerChart H p g x := by
  obtain ⟨g, hg, hg0, hl, hr⟩ := exists_analytic_fold_inverse hH h0 hd hi
  let x := fun t : ℝ => g (0, t)
  have hx0 : x 0 = p := hg0
  have ha : AnalyticAt ℝ (fun t : ℝ => ((0 : E), t)) 0 := analyticAt_const.prod analyticAt_id
  have hx : AnalyticAt ℝ x 0 := hg.comp_of_eq ha rfl
  have ht : Tendsto x (𝓝 0) (𝓝 p) := by simpa only [hx0] using hx.continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 0, foldMap H (x t) = (0, t) := ha.continuousAt.eventually hr
  have he' : ∀ᶠ t in 𝓝 0, H (x t) = 0 ∧ stateDet H (x t) = t :=
    he.mono fun _ eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have recover : ∀ᶠ y in 𝓝 p, H y = 0 → x (stateDet H y) = y := by
    filter_upwards [hl] with y hy h
    change g (H y, stateDet H y) = y at hy
    rwa [h] at hy
  let J := fun t => foldJacobian H (x t)
  have hJ : AnalyticAt ℝ J 0 := (analyticAt_foldJacobian hH).comp_of_eq hx hx0
  have hn : foldJacobian H p ≠ 0 := foldJacobian_ne_zero_iff.mpr hi
  have hn0 : J 0 ≠ 0 := by simpa only [J, hx0] using hn
  have hn' := hJ.continuousAt.eventually_ne hn0
  have hder : ∀ᶠ t in 𝓝 0, deriv x t ≠ 0 ∧
      HasDerivAt (fun s => (x s).2) (t / J t) t := by
    filter_upwards [ht.eventually hH.eventually_analyticAt, hx.eventually_analyticAt,
      he.eventually_nhds, hn'] with t h₁ h₂ h₃ h₄
    exact chart_derivative h₁ h₂.differentiableAt h₃ h₄
  have hf : HasDerivAt (fun t => (x t).2) 0 0 := by
    simpa only [zero_div] using hder.self_of_nhds.2
  have hs : HasDerivAt (deriv (fun t => (x t).2)) (1 / foldJacobian H p) 0 := by
    simpa only [J, hx0] using second_at_zero hJ hn0 (hder.mono fun _ h => h.2)
  have htwo : iteratedDeriv 2 (fun t => (x t).2) 0 = 1 / foldJacobian H p := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hs.deriv]
  exact ⟨g, x, hg, hg0, hl, hr, fun _ => rfl, hx, hx0, he', recover,
    chart_neighborhoods ht (analyticAt_stateDet hH) hd he' recover,
    hder.mono fun _ h => h.1, hn', hder.mono fun _ h => h.2, hf, hf.deriv, hs, htwo,
    htwo.trans_ne (one_div_ne_zero hn)⟩

end CQL.Folds
