module

public import CQL.Dynamics.TwoMenuForm
public import CQL.Dynamics.JointHistoryIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shared coordinates of two-menu histories

December C.6, lines 3989–4056. The outside coordinates have already
been frozen on the projected chain set. All quotients below are used
there with strictly positive denominators.
-/

namespace CQL
/-- The nonconstant scalar representation on the actual set of joint pairs. -/
public structure TwoMenuHistory {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (K : Set (Valuation S × Valuation S)) where
  flow : IsJointChainSet T β K
  form : TwoMenuForm T β (Prod.fst '' K)
end CQL

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.TwoMenuHistory

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (F : TwoMenuHistory T β K) {p q : Valuation S × Valuation S} {i : S}

def mass (v : Valuation S) : ℝ := ∑ i ∈ F.form.I, Real.exp ((β:ℝ) * v i)
def signal (v : Valuation S) : ℝ := F.form.Q (F.mass v)
def weight (z : E) : ℝ := F.form.H (F.mass z.1)
def mix (z : E) : ℝ := F.signal z.1
def Y : E → ℝ := F.flow.past F.weight
def M : E → ℝ := F.flow.past (fun z => F.weight z * F.mix z)
def mean (z : E) : ℝ := F.M z / F.Y z
def speed (z : E) : ℝ := F.weight z / F.Y z
def meanRate (z : E) : ℝ := F.speed z * (F.mix z - F.mean z)
def gain (_F : TwoMenuHistory T β K) (i : S) (z : E) : ℝ := propensity T β z.1 i / z.2 i
def gap (i : S) (z : E) : ℝ := z.1 i - F.form.a i - F.form.b i * F.mean z
def slope (i : S) (z : E) : ℝ := F.form.b i * (F.gain i z / F.speed z - 1)
def affine (u : ℝ) (i : S) : ℝ := F.form.a i + F.form.b i * u
def scalar (u : ℝ) : ℝ := F.signal (F.affine u)

theorem mass_pos (v : Valuation S) : 0 < F.mass v :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) F.form.ne

theorem smooth_mass : ContDiff ℝ 1 F.mass := by unfold mass; fun_prop

theorem smooth_signal : ContDiff ℝ 1 F.signal :=
  F.form.Qsmooth.comp_contDiff F.smooth_mass fun v => F.mass_pos v

theorem cont_mix : Continuous F.mix := F.smooth_signal.continuous.comp continuous_fst

theorem cont_weight : Continuous F.weight :=
  F.form.Hcont.comp_continuous (F.smooth_mass.continuous.comp continuous_fst)
    fun z => F.mass_pos z.1

theorem weight_pos (z : E) : 0 < F.weight z := F.form.Hpos _ (F.mass_pos z.1)

theorem cont_Y : ContinuousOn F.Y K := F.flow.continuousOn_past F.cont_weight.continuousOn

theorem cont_M : ContinuousOn F.M K :=
  F.flow.continuousOn_past (F.cont_weight.mul F.cont_mix).continuousOn

theorem Y_pos (hp : p ∈ K) : 0 < F.Y p :=
  F.flow.past_pos F.cont_weight.continuousOn (fun z _ => F.weight_pos z) hp

theorem speed_pos (hp : p ∈ K) : 0 < F.speed p := div_pos (F.weight_pos p) (F.Y_pos hp)

theorem gain_pos (i : S) (hp : p ∈ K) : 0 < F.gain i p :=
  div_pos (propensity_pos T β _ _) ((F.flow.domain hp).2.1 i)

theorem cont_mean : ContinuousOn F.mean K :=
  F.cont_M.div F.cont_Y (fun _ hp => (F.Y_pos hp).ne')

theorem cont_speed : ContinuousOn F.speed K :=
  F.cont_weight.continuousOn.div F.cont_Y (fun _ hp => (F.Y_pos hp).ne')

theorem cont_gain (i : S) : ContinuousOn (F.gain i) K :=
  ((continuous_apply i).comp ((contDiff_propensity T β).continuous.comp continuous_fst)).continuousOn.div
    ((continuous_apply i).comp continuous_snd).continuousOn (fun _ hp => ((F.flow.domain hp).2.1 i).ne')

theorem cont_gap (i : S) : ContinuousOn (F.gap i) K :=
  (((continuous_apply i).comp continuous_fst).continuousOn.sub continuousOn_const).sub
    (continuousOn_const.mul F.cont_mean)

theorem cont_slope (i : S) : ContinuousOn (F.slope i) K :=
  continuousOn_const.mul (((F.cont_gain i).div F.cont_speed
    (fun _ hp => (F.speed_pos hp).ne')).sub continuousOn_const)

theorem dense : Dense {u : ℝ | F.scalar u ≠ u} := F.form.dense

theorem rate_Y : F.flow.HasRate F.Y (fun z => F.weight z - F.Y z) :=
  F.flow.rate_past F.cont_weight.continuousOn

theorem rate_M : F.flow.HasRate F.M (fun z => F.weight z * F.mix z - F.M z) :=
  F.flow.rate_past (F.cont_weight.mul F.cont_mix).continuousOn

theorem rate_mean : F.flow.HasRate F.mean F.meanRate := by
  intro z hz t
  have hn := (F.Y_pos ((F.flow.orbit_spec hz).2.1 t)).ne'
  convert (F.rate_M z hz t).div (F.rate_Y z hz t) hn using 1
  · funext; rfl
  unfold meanRate mean speed
  field_simp
  ring

theorem prop (hi : i ∈ F.form.I) (hp : p ∈ K) :
    propensity T β p.1 i = Real.exp ((β:ℝ) * p.1 i) * F.weight p :=
  F.form.rates _ (mem_image_of_mem _ hp) i hi

theorem target (hi : i ∈ F.form.I) (hp : p ∈ K) :
    assessment T β p.1 i = F.form.a i + F.form.b i * F.mix p :=
  F.form.targets _ (mem_image_of_mem _ hp) i hi

theorem rate_v (hi : i ∈ F.form.I) :
    F.flow.HasRate (fun z => z.1 i) (fun z => F.gain i z *
      (F.form.a i + F.form.b i * F.mix z - z.1 i)) := by
  intro z hz t
  dsimp only
  rw [← F.target hi ((F.flow.orbit_spec hz).2.1 t)]
  exact (jointTrajectory_deriv_coords (F.flow.orbit_spec hz).2.2.2 (mem_univ t) i).1.hasDerivAt
    univ_mem

theorem rate_x (i : S) :
    F.flow.HasRate (fun z => z.2 i) (fun z => propensity T β z.1 i - z.2 i) := by
  intro z hz t
  exact (jointTrajectory_deriv_coords (F.flow.orbit_spec hz).2.2.2 (mem_univ t) i).2.hasDerivAt
    univ_mem

theorem rate_gap (hi : i ∈ F.form.I) :
    F.flow.HasRate (F.gap i)
      (fun z => F.slope i z * F.meanRate z - F.gain i z * F.gap i z) := by
  intro z hz t
  have hn := (F.speed_pos ((F.flow.orbit_spec hz).2.1 t)).ne'
  convert ((F.rate_v hi z hz t).sub_const (F.form.a i)).sub
    ((F.rate_mean z hz t).const_mul (F.form.b i)) using 1
  · funext; rfl
  unfold gap slope meanRate
  field_simp
  ring

end CQL.TwoMenuHistory
