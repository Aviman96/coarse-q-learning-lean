module

public import CQL.Folds.SingularTest

/-!
# Local real-analytic coordinates on the equilibrium graph

The inverse parameter is analytic on the ambient space. The forward
parametrization extends analytically to the other side of a boundary
point. The parameter is centered, with model interval [-β,∞) near zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Filter Set Regularity
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]

def graph (T : ReducedTree S) : Set (Plane S) :=
  {y | 0 ≤ y.2 ∧ equation T y = 0}

theorem mem_graph (T : ReducedTree S) (y : Plane S) :
    y ∈ graph T ↔ 0 ≤ y.2 ∧ IsSVE T y.2.toNNReal y.1 := by
  obtain ⟨v,b⟩ := y
  change (0 ≤ b ∧ equation T (v,b) = 0) ↔ 0 ≤ b ∧ IsSVE T b.toNNReal v
  refine and_congr_right fun hb => ?_
  simpa only [Real.coe_toNNReal b hb] using equation_iff T b.toNNReal v

structure Coordinate (T : ReducedTree S) (p : Plane S)
    (u : Plane S → ℝ) (x : ℝ → Plane S) : Prop where
  center : u p = 0
  base : x 0 = p
  parameter : AnalyticAt ℝ u p
  curve : AnalyticAt ℝ x 0
  left : ∀ᶠ y in 𝓝 p, y ∈ graph T → 0 ≤ p.2 + u y ∧ x (u y) = y
  right : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ p.2 + t → x t ∈ graph T ∧ u (x t) = t

variable {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem regular_coordinate (hv : IsSVE T β v) (hr : RegularAt T β v) :
    ∃ (u : Plane S → ℝ) (x : ℝ → Plane S),
      Coordinate T (v,(β:ℝ)) u x ∧ HasDerivAt (fun t => (x t).2) 1 0 ∧
        ∀ t, (x t).2 = (β:ℝ) + t := by
  obtain ⟨b,hb,ha,U,ho,hu,he⟩ := analytic_continuation T β hv hr
  let x (t : ℝ) := (b ((β:ℝ)+t),(β:ℝ)+t)
  let u (y : Plane S) := y.2 - (β:ℝ)
  have he' : ∀ᶠ t in 𝓝 (β:ℝ), U ∩ sveSet T t.toNNReal = {b (t.toNNReal : ℝ)} := by
    have hc : Tendsto Real.toNNReal (𝓝 (β:ℝ)) (𝓝 β) := by
      simpa using continuous_real_toNNReal.tendsto (β:ℝ)
    filter_upwards [hc.eventually he] with t ht
    exact ht.2.1
  have ht : Tendsto (fun t : ℝ => (β:ℝ)+t) (𝓝 0) (𝓝 (β:ℝ)) := by
    have hc : Continuous (fun t : ℝ => (β:ℝ) + t) := continuous_const.add continuous_id
    have hc' : Tendsto (fun t : ℝ => (β:ℝ)+t) (𝓝 0) (𝓝 ((β:ℝ)+0)) := hc.tendsto 0
    rwa [add_zero] at hc'
  have ha' : AnalyticAt ℝ b ((β:ℝ)+0) := by simpa using ha
  refine ⟨u,x,⟨sub_self _,by simp [x,hb],analyticAt_snd.sub analyticAt_const,
    (ha'.comp (f := fun t : ℝ => (β:ℝ)+t) (analyticAt_const.add analyticAt_id)).prod
      (analyticAt_const.add analyticAt_id),?_,?_⟩,(hasDerivAt_id' (0:ℝ)).const_add _,fun _ => rfl⟩
  · have hs : ∀ᶠ y : Plane S in 𝓝 (v,(β:ℝ)), y.1 ∈ U :=
      continuous_fst.continuousAt.eventually (ho.mem_nhds hu)
    filter_upwards [hs,continuous_snd.continuousAt.eventually he'] with y hy hy'
    intro h
    obtain ⟨h0,hv'⟩ := (mem_graph T y).mp h
    have hw : y.1 ∈ U ∩ sveSet T y.2.toNNReal := ⟨hy,hv'⟩
    rw [hy',mem_singleton_iff,Real.coe_toNNReal _ h0] at hw
    have ee : (β:ℝ) + u y = y.2 := by unfold u; abel
    change 0 ≤ (β:ℝ) + u y ∧ (b ((β:ℝ) + u y),(β:ℝ) + u y) = y
    rw [ee]
    exact ⟨h0,Prod.ext hw.symm rfl⟩
  · filter_upwards [ht.eventually he'] with t ht'
    intro h0
    have hh := show b (((β:ℝ)+t).toNNReal : ℝ) ∈ U ∩ sveSet T ((β:ℝ)+t).toNNReal by
      rw [ht']; exact mem_singleton _
    rw [Real.coe_toNNReal _ h0] at hh
    exact ⟨(mem_graph _ _).mpr ⟨h0,hh.2⟩,add_sub_cancel_left _ _⟩

end CQL.Folds
