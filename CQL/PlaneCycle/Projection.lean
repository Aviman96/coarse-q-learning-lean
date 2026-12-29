module

public import CQL.Examples.RobustLift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Projection and reconstruction of plane trajectories

The affine projection uses only the frequency coordinates. It is
continuous even on the ambient space. After imposing feasibility,
the invariant plane is a section of this projection.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ} {w γ : ℝ → Joint}

namespace Θ

def readPlane (θ : Θ) (z : Joint) := θ.project (sufficientToJoint z)

theorem read_continuous (θ : Θ) : Continuous θ.readPlane := by
  change Continuous (fun z : Joint => (z.1 0 / θ.a,(z.1 2 - θ.c) / θ.b))
  fun_prop

theorem plane_continuous (θ : Θ) : Continuous θ.plane := by
  change Continuous (fun x => (θ.freq x,θ.weighted x))
  refine Continuous.prodMk ?_ ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> dsimp [freq,X,Y] <;> fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> dsimp [weighted,X,Y] <;> fun_prop

theorem read_plane (θ : Θ) (q : ℝ × ℝ) : θ.readPlane (θ.plane q) = q :=
  θ.project_plane q

theorem plane_injective (θ : Θ) : Function.Injective θ.plane :=
  Function.LeftInverse.injective θ.read_plane

theorem plane_exact (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : w 0 ∈ range θ.plane) {t : ℝ} (ht : 0 ≤ t) :
    θ.plane (θ.readPlane (w t)) = w t := by
  have he := θ.invariant_plane hw ((θ.mem_plane_iff (hw.1 (mem_Ici.mpr le_rfl))).mp h₀) ht
  have hd := θ.plane_difference (hw.1 ht)
  rw [he] at hd
  exact (sub_eq_zero.mp hd).symm

theorem read_solution (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : w 0 ∈ range θ.plane) :
    IsIntegralCurveOn (θ.readPlane ∘ w) (fun _ => θ.field β) (Ici 0) := by
  have hz := (θ.mem_plane_iff (hw.1 (mem_Ici.mpr le_rfl))).mp h₀
  have he : ∀ s, θ.discrepancy s (sufficientToJoint (w 0)) = 0 := by
    intro s
    rw [← θ.errors_joint (hw.1 (mem_Ici.mpr le_rfl)),hz]
    rfl
  exact fun _ ht => θ.planar_flow hw.toJoint he ht

theorem plane_limits (hw : IsSufficientTrajectoryOn θ.tree β w (Ici 0))
    (h₀ : w 0 ∈ range θ.plane) :
    realTimeLimits w = θ.plane '' realTimeLimits (θ.readPlane ∘ w) := by
  ext x
  constructor
  · rintro ⟨t,ht,hl⟩
    have hu := θ.read_continuous.continuousAt.tendsto.comp hl
    refine ⟨θ.readPlane x,⟨t,ht,hu⟩,?_⟩
    apply tendsto_nhds_unique (θ.plane_continuous.continuousAt.tendsto.comp hu)
    apply hl.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop (0:ℝ))] with n hn
    exact (plane_exact hw h₀ hn).symm
  · rintro ⟨q,⟨t,ht,hl⟩,rfl⟩
    refine ⟨t,ht,(θ.plane_continuous.continuousAt.tendsto.comp hl).congr' ?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop (0:ℝ))] with n hn
    exact plane_exact hw h₀ hn

end Θ
end CQL.Cycling.Robust
