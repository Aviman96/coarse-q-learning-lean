module

public import CQL.Folds.LocalCoordinates

/-!
# Analytic charts and their overlaps

At positive sensitivity these are open interval charts. At zero they
restrict to the half-line. The inverses on the graph are restrictions
of analytic functions of ambient coordinates, so changes of chart
are analytic, including extensions at boundary points.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Filter Set Regularity
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}
    {p : Plane S} {u : Plane S → ℝ} {x : ℝ → Plane S}

theorem Coordinate.neighborhoods (c : Coordinate T p u x) :
    ∃ U V, IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      (∀ y ∈ U, AnalyticAt ℝ u y) ∧ (∀ t ∈ V, AnalyticAt ℝ x t) ∧
      BijOn x (V ∩ Ici (-p.2)) (U ∩ graph T) ∧
      InvOn u x (V ∩ Ici (-p.2)) (U ∩ graph T) := by
  obtain ⟨W,hw,ow,hp⟩ := mem_nhds_iff.mp (c.left.and c.parameter.eventually_analyticAt)
  have ht : Tendsto x (𝓝 0) (𝓝 p) := c.base ▸ c.curve.continuousAt
  obtain ⟨V,hv,ov,h0⟩ := mem_nhds_iff.mp
    (c.right.and (c.curve.eventually_analyticAt.and (ht (ow.mem_nhds hp))))
  let U := W ∩ u ⁻¹' V
  have ou : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    exact inter_mem (ow.mem_nhds hy.1)
      ((hw hy.1).2.continuousAt.preimage_mem_nhds (ov.mem_nhds hy.2))
  have hu : p ∈ U := ⟨hp,show u p ∈ V by rwa [c.center]⟩
  have hr {t : ℝ} (ht' : t ∈ V ∩ Ici (-p.2)) := (hv ht'.1).1 (by have h : -p.2 ≤ t := ht'.2; linarith)
  have inv : InvOn u x (V ∩ Ici (-p.2)) (U ∩ graph T) :=
    ⟨fun _ h => (hr h).2,fun _ hy => ((hw hy.1.1).1 hy.2).2⟩
  refine ⟨U,V,ou,hu,ov,h0,fun _ hy => (hw hy.1).2,fun _ ht' => (hv ht').2.1,
    inv.bijOn ?_ ?_,inv⟩
  · intro t h
    exact ⟨⟨(hv h.1).2.2,show u (x t) ∈ V by rw [(hr h).2]; exact h.1⟩,(hr h).1⟩
  · intro y h
    exact ⟨h.1.2,by change -p.2 ≤ u y; linarith [((hw h.1.1).1 h.2).1]⟩

omit [DecidableEq S] in
theorem coordinate_transition {w : Plane S → ℝ} {t : ℝ}
    (hx : AnalyticAt ℝ x t) (hw : AnalyticAt ℝ w (x t)) :
    AnalyticAt ℝ (w ∘ x) t := hw.comp hx

theorem fold_coordinate (hv : IsSVE T β v) (hs : ¬ RegularAt T β v)
    {g : Plane S → Plane S} (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) :
    Coordinate T (v,(β:ℝ)) (stateDet (equation T)) x := by
  have hb := singular_pos hv hs
  have hd := not_ne_iff.mp (mt (state_regular T β v).mp hs)
  have ha := analyticAt_stateDet (analytic_equation T (v,(β:ℝ)))
  refine ⟨hd,c.at_zero,ha,c.analytic,?_,?_⟩
  · have hh : ∀ᶠ y in 𝓝 (v,(β:ℝ)), 0 < (β:ℝ) + stateDet (equation T) y :=
      (continuousAt_const.add ha.continuousAt).eventually
        (lt_mem_nhds (by change 0 < (β:ℝ) + stateDet (equation T) (v,(β:ℝ)); rw [hd,add_zero]; exact hb))
    filter_upwards [c.recover,hh] with y hy hh'
    exact fun h => ⟨hh'.le,hy h.2⟩
  · have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (x t).2 :=
      c.analytic.continuousAt.snd.eventually (lt_mem_nhds (by change 0 < (x 0).2; rw [c.at_zero]; exact hb))
    filter_upwards [c.equations,hh] with t ht ht'
    exact fun _ => ⟨⟨ht'.le,ht.1⟩,ht.2⟩

end CQL.Folds
