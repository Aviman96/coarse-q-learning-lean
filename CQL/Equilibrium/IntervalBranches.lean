module

public import CQL.Equilibrium.ContinuationFiber
public import CQL.Math.AnalyticBranches
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Analytic SVE branches on every regular interval

December B.1(ii), p. 61, lines 2771–2773 and pp. 62–63, lines 2908–2912.
We need only a given interval of positive sensitivities with all roots
regular. The construction also works when the interval is unbounded.
-/

public section

namespace CQL.Regularity

open Filter Set Continuation
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Restrict the full local continuation to the sensitivity coordinate.
Positivity ensures that the real parameter is unchanged by the projection
onto nonnegative sensitivities throughout the chosen neighborhood. -/
private theorem local_sections (T : ReducedTree S) {I : Set ℝ} (hpos : I ⊆ Ioi 0)
    (hr : ∀ β : Sensitivity, (β : ℝ) ∈ I → Regular T β) :
    HasLocalAnalyticSections (fun x => sveSet T x.toNNReal) I := by
  intro x hx
  have hx' : 0 < x := hpos hx
  let z (t : ℝ) : Point T.support := (T.parameters,t.toNNReal)
  have hz : Continuous z := continuous_const.prodMk continuous_real_toNNReal
  have hreg : Regular (tree (z x)) (z x).2 :=
    hr x.toNNReal (by rw [Real.coe_toNNReal x hx'.le]; exact hx)
  obtain ⟨_,g,V,_,hv,_,h⟩ := parameter_continuation (z x) hreg
  let e (t : ℝ) : Ambient T.support := ((T.parameters.mass,T.parameters.payoff),t)
  let b (i : ↥(sveSet T x.toNNReal)) (t : ℝ) := g i (e t)
  have hu : ∀ᶠ y : ℝ in 𝓝 x,
      (∀ i : ↥(sveSet T x.toNNReal),
        AnalyticAt ℝ (b i) y ∧ V i ∩ sveSet T y.toNNReal = {b i y}) ∧
      range (fun i => b i y) = sveSet T y.toNNReal := by
    filter_upwards [(hz.tendsto x).eventually h,Ioi_mem_nhds hx'] with y hy hy'
    have hc : coords (z y) = e y := by
      simp only [coords,z,e,Real.coe_toNNReal y (le_of_lt hy')]
    obtain ⟨ha,hb,_,hR,_⟩ := hy
    rw [hc] at ha hb hR
    refine ⟨fun i => ⟨?_,hb i⟩,hR⟩
    exact (ha i).comp (f := e) (analyticAt_const.prod analyticAt_id)
  obtain ⟨U,huU,hU⟩ := eventually_iff_exists_mem.mp hu
  refine ⟨U,huU,?_⟩
  intro y hy v hvy
  obtain ⟨i,rfl⟩ := (show v ∈ range (fun i => b i y) from (hU y hy).2.symm ▸ hvy)
  have hi : b i y ∈ V i ∩ sveSet T y.toNNReal := by
    rw [((hU y hy).1 i).2]
    exact mem_singleton _
  exact ⟨b i,V i,(hv _).2.mem_nhds hi.1,fun t ht => (hU t ht).1 i⟩

/-- On any nonempty open interval of positive sensitivities with all SVE
regular, finitely many disjoint real-analytic graphs exhaust the SVE.
A single choice of labels works simultaneously throughout the interval. -/
theorem interval_branches (T : ReducedTree S) {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hconn : IsPreconnected I) (hpos : I ⊆ Ioi 0)
    (hr : ∀ β : Sensitivity, (β : ℝ) ∈ I → Regular T β) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n → ℝ → Valuation S,
      (∀ i, AnalyticOnNhd ℝ (b i) I) ∧
      ∀ β : Sensitivity, (β : ℝ) ∈ I → Function.Injective (fun i => b i β) ∧
        range (fun i => b i β) = sveSet T β := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,_,hb,he⟩ := (local_sections T hpos hr).branches hI hconn hx
  have hx' : 0 < x := hpos hx
  have hrx := hr x.toNNReal (by rw [Real.coe_toNNReal x hx'.le]; exact hx)
  let _ := (finite_of_regular T hrx).fintype
  let e := (Fintype.equivFin ↥(sveSet T x.toNNReal)).symm
  have hn := Fintype.card_pos_iff.mpr (sveSet_nonempty_isCompact T x.toNNReal).1.to_subtype
  refine ⟨_,hn,b ∘ e,fun i => hb (e i),?_⟩
  intro β hβ
  obtain ⟨hi,hh⟩ := he (β : ℝ) hβ
  rw [Real.toNNReal_coe] at hh
  exact ⟨hi.comp e.injective,(e.surjective.range_comp (fun i => b i β)).trans hh⟩

end CQL.Regularity
