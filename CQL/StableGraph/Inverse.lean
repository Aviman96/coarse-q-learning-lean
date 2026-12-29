module

public import CQL.StableGraph.Solutions

/-! # The restriction of an actual signed segment to the plane -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust.Θ

open Set Filter AnalyticFlow StableGraph
open scoped Topology

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
  {z : JointChart} {y : Joint} {p : ℝ × ℝ} {t : ℝ}

theorem plane_segment {w : JointChart}
    (hr : Reaches θ.chartOpen (θ.skewField β) (p,0) t w) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ γ t = w.1 ∧
      IsIntegralCurveOn γ (fun _ => θ.field β) (uIcc 0 t) := by
  obtain ⟨η,he,hf,hm,hd⟩ := hr
  refine ⟨fun s => (η s).1, congrArg Prod.fst he, congrArg Prod.fst hf, ?_⟩
  intro s hs
  have hh := uIcc_subset_uIcc_left hs
  have hz : Reaches θ.chartOpen (θ.skewField β) (p,0) s (η s) :=
    ⟨η,he,rfl,hm.mono_left hh, hd.mono hh⟩
  have hn : (η s).2 = 0 := by rw [θ.normal_segment hz,smul_zero]
  have hv : θ.skewField β (η s) = (θ.field β (η s).1,0) := by
    have hu : ((η s).1,(0 : Valuation Classes)) = η s := Prod.ext rfl hn.symm
    exact (congrArg (θ.skewField β) hu).symm.trans (θ.skew_plane β (hm hs))
  have h := (hd s hs).fst
  simp only [hv] at h
  exact h

theorem plane_decrease (R : PlanarSource.Repeller (θ.field β) p)
    {q : ℝ × ℝ} (ht : 0 ≤ t) (hq : R.P.value (q-p) < R.ε)
    (hr : ((q,(0:Valuation Classes)),-t) ∈ domain θ.chartOpen (θ.skewField β)) :
    Real.exp (R.P.rate * t) * (R.P.d *
      ‖(flow θ.chartOpen (θ.skewField β) ((q,0),-t)).1 - p‖^2) ≤
        2 * R.P.size * ‖q - p‖^2 := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := θ.plane_segment (reaches_flow hr)
  change γ 0 = q at h₀
  change γ (-t) = (flow θ.chartOpen (θ.skewField β) ((q,0),-t)).1 at h₁
  rw [uIcc_of_ge (neg_nonpos.mpr ht)] at hγ
  have he := R.backward_bound (neg_nonpos.mpr ht) hγ (by rwa [h₀])
  rw [h₀,h₁,zero_sub,neg_neg] at he
  exact (mul_le_mul_of_nonneg_left (R.P.lower _) (Real.exp_pos _).le).trans
    (he.trans (R.P.upper _))

end CQL.Cycling.Robust.Θ
