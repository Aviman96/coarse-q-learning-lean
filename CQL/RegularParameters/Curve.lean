module

public import CQL.RegularParameters.Charts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Analytic fibers at every regular value

December 24, lines 2954–2956. A functional on the one-dimensional kernel
completes the full-row-rank derivative to a square invertible derivative.
This proves the embedded-curve assertion on the exact complement of the
critical values, without imposing nondegeneracy of folds there.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Folds Function Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem extra_coordinate {D : E × ℝ →L[ℝ] E} (hs : Surjective D) :
    ∃ L : E × ℝ →L[ℝ] ℝ, Injective (D.prod L) := by
  let K := LinearMap.ker D.toLinearMap
  have he : Module.finrank ℝ K = Module.finrank ℝ ℝ := by
    have hh := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Surjective D.toLinearMap from hs),
      finrank_top,Module.finrank_prod] at hh
    exact Nat.add_left_cancel hh
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  obtain ⟨g,hg⟩ := LinearMap.exists_extend e.toLinearMap
  refine ⟨g.toContinuousLinearMap,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro v hv
  let w : K := ⟨v,show D v = 0 from congrArg Prod.fst hv⟩
  have h : e w = e 0 := by
    rw [map_zero]
    exact (DFunLike.congr_fun hg w).symm.trans (congrArg Prod.snd hv)
  exact congrArg Subtype.val (e.injective h)

private theorem local_inverse {f : E → E} {p : E} (ha : AnalyticAt ℝ f p)
    (hz : f p = 0) (hi : Injective (fderiv ℝ f p)) :
    ∃ g : E → E, AnalyticAt ℝ g 0 ∧ g 0 = p ∧
      (∀ᶠ y in 𝓝 p, g (f y) = y) ∧ (∀ᶠ z in 𝓝 0, f (g z) = z) := by
  have hc : ContDiffAt ℝ ω f p := ha.contDiffAt
  let D := fderiv ℝ f p
  have hn : LinearMap.det D.toLinearMap ≠ 0 := by
    rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
    exact hi
  let e := D.toContinuousLinearEquivOfDetNeZero hn
  have he : HasFDerivAt f e.toContinuousLinearMap p := by
    rw [show e.toContinuousLinearMap = D from D.coe_toContinuousLinearEquivOfDetNeZero hn]
    exact ha.differentiableAt.hasFDerivAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  rw [← hz]
  exact ⟨hc.localInverse he hω,(hc.to_localInverse he hω).analyticAt,
    hc.localInverse_apply_image he hω,(hc.hasStrictFDerivAt he hω).eventually_left_inverse,
    (hc.hasStrictFDerivAt he hω).eventually_right_inverse⟩

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem positive_chart {T : ReducedTree S} {p : Plane S}
    (hp : 0 < p.2) (hz : equation T p = 0) (hs : Surjective (fderiv ℝ (equation T) p)) :
    ∃ u x, Coordinate T p u x := by
  obtain ⟨L,hL⟩ := extra_coordinate hs
  let u (y : Plane S) := L y - L p
  let f (y : Plane S) := (equation T y,u y)
  have hc : u p = 0 := sub_self _
  have hu : AnalyticAt ℝ u p := (L.analyticAt p).sub analyticAt_const
  have ha := analytic_equation T p
  have hd : HasFDerivAt f ((fderiv ℝ (equation T) p).prod L) p :=
    ha.differentiableAt.hasFDerivAt.prodMk (L.hasFDerivAt.sub_const _)
  have hi : Injective (fderiv ℝ f p) := by rw [hd.fderiv]; exact hL
  obtain ⟨g,hg,hg0,hl,hr⟩ := local_inverse (f := f) (ha.prod hu) (Prod.ext hz hc) hi
  let x (t : ℝ) := g (0,t)
  have he : AnalyticAt ℝ (fun t : ℝ => ((0 : Valuation S),t)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hx : AnalyticAt ℝ x 0 := hg.comp_of_eq he rfl
  have hx0 : x 0 = p := hg0
  refine ⟨u,x,⟨hc,hx0,hu,hx,?_,?_⟩⟩
  · have hh : ∀ᶠ y in 𝓝 p, 0 < p.2 + u y :=
      (continuousAt_const.add hu.continuousAt).eventually (lt_mem_nhds
        (show 0 < p.2 + u p by rwa [hc,add_zero]))
    filter_upwards [hl,hh] with y hy hy' h
    change g (equation T y,u y) = y at hy
    rw [h.2] at hy
    exact ⟨hy'.le,hy⟩
  · have hh : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (x t).2 :=
      hx.continuousAt.snd.eventually (lt_mem_nhds (show 0 < (x 0).2 by rwa [hx0]))
    have hh' : ∀ᶠ t in 𝓝 (0 : ℝ), f (x t) = (0,t) := he.continuousAt.eventually hr
    filter_upwards [hh,hh'] with t ht ht' _
    exact ⟨⟨ht.le,congrArg Prod.fst ht'⟩,congrArg Prod.snd ht'⟩

/-- Each coordinate has analytic ambient extensions in both directions.
`Coordinate.neighborhoods` gives the open sets with the relative half-line
condition in the parameter and all nearby graph points in the image. -/
structure EmbeddedCurve (T : ReducedTree S) : Prop where
  positive : ∀ p : Plane S, 0 < p.2 → equation T p = 0 → ∃ u x, Coordinate T p u x
  unique_boundary : ∃! v, IsSVE T 0 v
  identity : ∀ v, fderiv ℝ (fun w => equation T (w,0)) v = ContinuousLinearMap.id ℝ _
  boundary : ∀ v, IsSVE T 0 v →
    ∃ u x, Coordinate T (v,0) u x ∧ ∀ t, (x t).2 = t

theorem boundary_chart (T : ReducedTree S) (v : Valuation S) (hv : IsSVE T 0 v) :
    ∃ u x, Coordinate T (v,0) u x ∧ ∀ t, (x t).2 = t := by
  obtain ⟨u,x,h,_,he⟩ := regular_coordinate hv (Regularity.regular_zero T v hv)
  exact ⟨u,x,h,fun t => (he t).trans (zero_add _)⟩

namespace Regime
variable (r : Regime H P) {p : P}

structure RegularFiber (hp : p ∈ r.domain) : Prop where
  projection : ∀ x, (p,x) ∈ r.manifold → Surjective (projectionDerivative r.h (p,x))
  rank : ∀ x, (p,x) ∈ r.manifold → Surjective (fderiv ℝ (equation (r.tree hp)) x)
  curve : EmbeddedCurve (r.tree hp)

theorem regularFiber_iff (hp : p ∈ r.domain) : r.RegularFiber hp ↔ p ∉ r.bad := by
  constructor
  · rintro h ⟨x,hx,hn⟩
    exact hn (h.projection x hx)
  · intro hn
    have hπ (x : Plane S) (hx : (p,x) ∈ r.manifold) : Surjective (projectionDerivative r.h (p,x)) :=
      by_contra fun h => hn ⟨x,hx,h⟩
    have hr (x : Plane S) (hx : (p,x) ∈ r.manifold) :=
      (r.regular_iff hp x).mp (hπ x hx)
    refine ⟨hπ,hr,⟨?_,existsUnique_isSVE_zero _,state_zero _,boundary_chart _⟩⟩
    intro x hpos he
    exact positive_chart hpos he (hr x ⟨⟨hp,hpos⟩,(congrFun (r.slice hp) x).trans he⟩)

end Regime
end CQL.RegularParameters
