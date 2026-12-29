module

public import CQL.Degree.LocalDegree
public import CQL.Direct.AllFibers
public import CQL.Equilibrium.EquilibriumIndex
public import CQL.Equilibrium.ContinuationBound
import Mathlib.Topology.Separation.Hausdorff

/-!
# Nonzero index implies essentiality on the full fixed-support parameter space

The perturbation may change the supported menu probabilities, all payoffs
on available incidences and sensitivity at once. At the endpoint or with
collapsed payoff axes we keep exactly the ordinary ambient valuation norm.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open Set Filter Metric CQL.Orientation
open scoped Topology ContDiff

theorem family_close {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {H : X → Space ι → Space ι} (h : Continuous (Function.uncurry H))
    (x : X) (p : Space ι) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, Close (H y) (H x) p r ε := by
  let U := {z : X × Space ι | ‖H z.1 z.2 - H x z.2‖ < ε}
  have ho : IsOpen U := isOpen_lt
    (h.sub (h.comp ((continuous_const (y := x)).prodMk continuous_snd))).norm continuous_const
  have hs : ({x} : Set X) ×ˢ closedBall p r ⊆ U := by
    rintro ⟨y,v⟩ ⟨hy,_⟩
    have he : y = x := hy
    simp [U,he,hε]
  obtain ⟨W,B,hW,_,hx,hB,hWB⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) ho hs
  filter_upwards [hW.mem_nhds (hx (mem_singleton x))] with y hy
  exact fun v hv => hWB (show (y,v) ∈ W ×ˢ B from ⟨hy,hB hv⟩)

open Regularity Regularity.Continuation
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
    (β : Sensitivity) {H : MenuSupport S}

def equilibriumIndex (v : Valuation S) : ℤ := index (residual T β) v

theorem admissible : Admissible (residual T β) :=
  ⟨residual_smooth T β,residual_bound T β⟩

theorem finite : (zeros (residual T β)).Finite := by
  rw [zeros_residual]
  exact Direct.finite_all_fibers T β

theorem regular_rule {p : Valuation S} (hp : IsSVE T β p) (hr : RegularAt T β p) :
    equilibriumIndex T β p = if 0 < orientationDet T β p then 1 else -1 := by
  have hz : residual T β p = 0 := sub_eq_zero.mpr hp
  have hn : jac (residual T β) p ≠ 0 := by
    rw [residual_jac]
    exact orientation_ne T β hr
  rw [equilibriumIndex,index_regular (admissible T β) hz hn,orientation,residual_jac]

theorem public_continuity :
    Continuous (fun z : Point H × Valuation S => residual (tree z.1) z.1.2 z.2) := by
  have he : (fun z : Point H × Valuation S => Regularity.residual (tree z.1) z.1.2 z.2) =
      -(fun z : Point H × Valuation S => normalizedDrift (tree z.1) z.1.2 z.2) := by
    funext z
    rw [Pi.neg_apply,normalizedDrift,neg_sub,Regularity.residual]
  rw [he]
  exact (continuous_drift (H := H)).neg

theorem essential (x : Point H) {p : Valuation S}
    (hi : equilibriumIndex (tree x) x.2 p ≠ 0) {U : Set (Valuation S)} (hu : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 x, ∃ w ∈ U, IsSVE (tree y) y.2 w := by
  obtain ⟨a,ha,ha'⟩ := nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨r,hr,hc⟩ := isolated_ball (finite (tree x) x.2) p
  have hs := index_certificate (admissible (tree x) x.2) (lt_min ha hr)
    (hc.mono (min_le_right a r))
  obtain ⟨ε,hε,he⟩ := near_regular_targets hs hi
  filter_upwards [family_close (H := fun y : Point H => residual (tree y) y.2)
    public_continuity x p (min a r) hε] with y hy
  obtain ⟨w,hw,hg⟩ := he (admissible (tree y) y.2) hy
  exact ⟨w,ha' (closedBall_subset_closedBall (min_le_left _ _) hw),sub_eq_zero.mp hg⟩

end CQL.Degree
