module

public import CQL.WitnessJets.Expansion
import Mathlib.Tactic.Ring

/-!
# Central equations and the quadratic part of the higher-corank witness

December 24, Appendix B.1, lines 3205–3224. At sensitivity one, after
auxiliary elimination and positive row rescaling, T has three contributions
and X has two. Y uses the same function as X with y in place of x.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Real
open scoped Topology
namespace CQL.WitnessJets

/-- The central T equation, in the order T, TX, TY. -/
def T (t x y : ℝ) : ℝ :=
  (t * A (exp t) - B payT (exp t)) +
    (t * A (exp t + exp x) - B payPair (exp t + exp x)) +
    (t * A (exp t + exp y) - B payPair (exp t + exp y))

/-- The central X equation, also used for Y. The payoff in the pair group is zero. -/
def X (t x : ℝ) : ℝ :=
  (x * A (exp x) - B payX (exp x)) + x * A (exp t + exp x)

@[simp] theorem T_zero : T 0 0 0 = 0 := by
  simp [T, payT_spec.1, payPair_spec.1, one_add_one_eq_two]

@[simp] theorem X_zero : X 0 0 = 0 := by
  simp [X, payX_spec.1]

private theorem t3 : (fun z : ℝ × ℝ × ℝ => z.1) =O[𝓝 0] (fun z => ‖z‖) :=
  IsBigO.of_norm_le norm_fst_le

private theorem x3 : (fun z : ℝ × ℝ × ℝ => z.2.1) =O[𝓝 0] (fun z => ‖z‖) :=
  IsBigO.of_norm_le fun z => (norm_fst_le z.2).trans (norm_snd_le z)

private theorem y3 : (fun z : ℝ × ℝ × ℝ => z.2.2) =O[𝓝 0] (fun z => ‖z‖) :=
  IsBigO.of_norm_le fun z => (norm_snd_le z.2).trans (norm_snd_le z)

private theorem t2 : (fun z : ℝ × ℝ => z.1) =O[𝓝 0] (fun z => ‖z‖) :=
  IsBigO.of_norm_le norm_fst_le

private theorem x2 : (fun z : ℝ × ℝ => z.2) =O[𝓝 0] (fun z => ‖z‖) :=
  IsBigO.of_norm_le norm_snd_le

/-- A cubic bound on the joint T remainder. Each pair subtracts a square
of a sum, giving the factor −2 in the mixed coefficient. -/
theorem T_cubic :
    (fun z : ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2 -
      (z.1^2 + (k-2)*z.1*(z.2.1+z.2.2) - z.2.1^2 - z.2.2^2))
    =O[𝓝 0] (fun z => ‖z‖^3) := by
  have hs := singleton_cubic t3 payT
  have hx := pair_cubic t3 x3 t3 payPair payPair_spec.1 payPair_spec.2.1
  have hy := pair_cubic t3 y3 t3 payPair payPair_spec.1 payPair_spec.2.1
  refine ((hs.add hx).add hy).congr_left fun z => ?_
  simp only [T, payT_spec.1, payT_spec.2.1, payT_spec.2.2, payPair_spec.2.2]
  ring

/-- The X remainder has a cubic bound in its own two variables. -/
theorem X_cubic :
    (fun z : ℝ × ℝ => X z.1 z.2 - k*z.1*z.2) =O[𝓝 0] (fun z => ‖z‖^3) := by
  have hs := singleton_cubic x2 payX
  have hz : B 0 = (fun _ => 0) := funext B_zero
  have hp := pair_cubic t2 x2 x2 0 (B_zero 2) (by simp [hz])
  refine (hs.add hp).congr_left fun z => ?_
  simp [X, payX_spec.1, payX_spec.2.1, payX_spec.2.2, hz]
  ring

/-- On the T axis the prescribed own quadratic coefficient is one. -/
theorem T_axis_cubic :
    (fun t => T t 0 0 - t^2) =O[𝓝 0] (fun t : ℝ => t^3) := by
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  rw [← isBigO_norm_right]
  simpa [Function.comp_def, norm_pow] using T_cubic.comp_tendsto ht

/-- At t = 0 the X and Y axis residuals vanish to at least third order. -/
theorem X_axis_cubic : (fun x => X 0 x) =O[𝓝 0] (fun x : ℝ => x^3) := by
  have ht : Tendsto (fun x : ℝ => ((0 : ℝ), x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [← isBigO_norm_right]
  simpa [Function.comp_def, norm_pow] using X_cubic.comp_tendsto ht

theorem T_isLittleO :
    (fun z : ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2 -
      (z.1^2 + (k-2)*z.1*(z.2.1+z.2.2) - z.2.1^2 - z.2.2^2))
    =o[𝓝 0] (fun z => ‖z‖^2) :=
  T_cubic.trans_isLittleO (isLittleO_norm_pow_norm_pow (by decide : 2 < 3))

theorem X_isLittleO :
    (fun z : ℝ × ℝ => X z.1 z.2 - k*z.1*z.2) =o[𝓝 0] (fun z => ‖z‖^2) :=
  X_cubic.trans_isLittleO (isLittleO_norm_pow_norm_pow (by decide : 2 < 3))

/-- The full linear term in T vanishes. -/
theorem T_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2)
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  have htx := ((t3.const_mul_left (k-2)).mul (x3.add y3)).congr_right
    (g₂ := fun z => ‖z‖^2) fun _ => (sq _).symm
  have hq := (((t3.pow 2).add htx).sub (x3.pow 2)).sub (y3.pow 2)
  have ho := (T_isLittleO.isBigO.add hq).trans_isLittleO
    (isLittleO_norm_pow_id (by decide : 1 < 2))
  simpa [hasFDerivAt_iff_isLittleO] using ho

/-- The full linear term in X vanishes, and hence so does that in Y. -/
theorem X_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℝ × ℝ => X z.1 z.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  have hq := ((t2.const_mul_left k).mul x2).congr_right
    (g₂ := fun z => ‖z‖^2) fun _ => (sq _).symm
  have ho := (X_isLittleO.isBigO.add hq).trans_isLittleO
    (isLittleO_norm_pow_id (by decide : 1 < 2))
  simpa [hasFDerivAt_iff_isLittleO] using ho

theorem T_fderiv_zero : fderiv ℝ (fun z : ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2) 0 = 0 :=
  T_hasFDerivAt_zero.fderiv

theorem X_fderiv_zero : fderiv ℝ (fun z : ℝ × ℝ => X z.1 z.2) 0 = 0 :=
  X_hasFDerivAt_zero.fderiv

end CQL.WitnessJets
