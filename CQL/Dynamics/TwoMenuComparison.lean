module

public import CQL.Dynamics.TwoMenuHistory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint two-menu comparison and equality cases

December C.6, (C.8)–(C.9), physical pp. 77–78. Fix a trial valuation u
before taking any orbital derivatives. Exponential convexity gives a
nonnegative slack for every u. At the observed valuation this proves
(C.8), and differentiating in u at equality identifies the two speeds.
No sign condition is imposed on the incidence-mean differences.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.TwoMenuHistory

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (F : TwoMenuHistory T β K) {p q : Valuation S × Valuation S} {i : S}

def slack (i : S) (u : ℝ) (z : E) : ℝ :=
  z.2 i * (Real.exp (-((β : ℝ) * u)) - Real.exp (-((β : ℝ) * z.1 i))) +
    (β : ℝ) * ((u - F.form.a i) * F.Y z - F.form.b i * F.M z)

theorem cont_slack (i : S) (u : ℝ) : ContinuousOn (F.slack i u) K := by
  refine ContinuousOn.add ?_ (continuousOn_const.mul
    ((continuousOn_const.mul F.cont_Y).sub (continuousOn_const.mul F.cont_M)))
  fun_prop

private theorem calc_slack (v x a b H Q Y M u B : ℝ) (hx : 0 < x) :
    H * (Real.exp (B * (v-u)) - 1 - B * (v-u)) -
      (x * (Real.exp (-(B*u)) - Real.exp (-(B*v))) + B * ((u-a)*Y - b*M)) =
    (Real.exp (B*v) * H - x) * (Real.exp (-(B*u)) - Real.exp (-(B*v))) +
    x * -(Real.exp (-(B*v)) * -(B * ((Real.exp (B*v)*H/x) * (a + b*Q - v)))) +
    B * ((u-a) * (H-Y) - b * (H*Q-M)) := by
  rw [mul_sub B v u, sub_eq_add_neg (B*v), Real.exp_add, Real.exp_neg (B*v)]
  have he := (Real.exp_pos (B*v)).ne'
  field_simp
  ring

theorem rate_slack (hi : i ∈ F.form.I) (u : ℝ) :
    F.flow.HasRate (F.slack i u) (fun z =>
      F.weight z * (Real.exp ((β:ℝ) * (z.1 i-u)) - 1 - (β:ℝ) * (z.1 i-u)) - F.slack i u z) := by
  intro z hz t
  have ht := (F.flow.orbit_spec hz).2.1 t
  have hv := ((((F.rate_v hi z hz t).const_mul (β:ℝ)).neg).exp).const_sub (Real.exp (-((β:ℝ)*u)))
  have hy := ((F.rate_Y z hz t).const_mul (u - F.form.a i)).sub
    ((F.rate_M z hz t).const_mul (F.form.b i))
  convert ((F.rate_x i z hz t).mul hv).add (hy.const_mul (β:ℝ)) using 1
  · funext; rfl
  dsimp only [slack, gain]
  rw [F.prop hi ht]
  exact calc_slack _ _ _ _ _ _ _ _ _ _ ((F.flow.domain ht).2.1 i)

theorem slack_nonneg (hi : i ∈ F.form.I) (u : ℝ) (hp : p ∈ K) : 0 ≤ F.slack i u p := by
  obtain ⟨z,hz,hmin⟩ :=
    F.flow.compact.exists_isMinOn F.flow.nonempty (F.cont_slack i u)
  have he := sub_eq_zero.mp ((F.rate_slack hi u).eq_zero hz hmin)
  apply le_trans _ (hmin hp)
  rw [← he]
  exact mul_nonneg (F.weight_pos z).le (by linarith [Real.add_one_le_exp ((β:ℝ)*(z.1 i-u))])

theorem slack_at (i : S) (hp : p ∈ K) :
    F.slack i (p.1 i) p = (β:ℝ) * F.Y p * F.gap i p := by
  have hn := (F.Y_pos hp).ne'
  unfold slack gap mean
  field_simp
  ring

theorem gap_nonneg (hi : i ∈ F.form.I) (hp : p ∈ K) : 0 ≤ F.gap i p := by
  have h := F.slack_nonneg hi (p.1 i) hp
  rw [F.slack_at i hp] at h
  exact nonneg_of_mul_nonneg_right h (mul_pos F.form.pos (F.Y_pos hp))

theorem gain_eq_of_gap_eq_zero (hi : i ∈ F.form.I) (hp : p ∈ K) (he : F.gap i p = 0) :
    F.gain i p = F.speed p := by
  have hm : IsLocalMin (fun u => F.slack i u p) (p.1 i) := by
    refine Eventually.of_forall fun u => ?_
    change F.slack i (p.1 i) p ≤ F.slack i u p
    rw [F.slack_at i hp, he, mul_zero]
    exact F.slack_nonneg hi _ hp
  have hd : HasDerivAt (fun u => F.slack i u p)
      ((β:ℝ) * (F.Y p - p.2 i * Real.exp (-((β:ℝ)*p.1 i)))) (p.1 i) := by
    have d := hasDerivAt_id' (p.1 i)
    convert ((((d.const_mul (β:ℝ)).neg.exp.sub_const
      (Real.exp (-((β:ℝ)*p.1 i)))).const_mul (p.2 i))).add
        ((((d.sub_const (F.form.a i)).mul_const (F.Y p)).sub_const
          (F.form.b i * F.M p)).const_mul (β:ℝ)) using 1
    · funext; rfl
    simp only [Pi.neg_apply]
    ring
  have hY := sub_eq_zero.mp ((mul_eq_zero.mp (hm.hasDerivAt_eq_zero hd)).resolve_left F.form.pos.ne')
  have hx := ((F.flow.domain hp).2.1 i).ne'
  have hex := (Real.exp_pos ((β:ℝ)*p.1 i)).ne'
  unfold gain speed
  rw [F.prop hi hp, hY, Real.exp_neg]
  field_simp

theorem slope_eq_zero (hi : i ∈ F.form.I) (hp : p ∈ K) (he : F.gap i p = 0) :
    F.slope i p = 0 := by
  rw [slope, F.gain_eq_of_gap_eq_zero hi hp he, div_self (F.speed_pos hp).ne', sub_self, mul_zero]

theorem mass_mono (hp : p ∈ K) :
    F.mass (F.affine (F.mean p)) ≤ F.mass p.1 := by
  apply Finset.sum_le_sum
  intro i hi
  have h := F.gap_nonneg hi hp
  unfold gap at h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by unfold affine; linarith) F.form.pos.le)

theorem scalar_le_mix (hp : p ∈ K) : F.scalar (F.mean p) ≤ F.mix p :=
  F.form.Qmono.monotoneOn (F.mass_pos _) (F.mass_pos _) (F.mass_mono hp)

theorem scalar_eq_mix (he : ∀ i ∈ F.form.I, F.gap i p = 0) :
    F.scalar (F.mean p) = F.mix p := by
  unfold scalar mix signal
  apply congrArg F.form.Q
  apply Finset.sum_congr rfl
  intro i hi
  have h := he i hi
  unfold gap at h
  rw [show F.affine (F.mean p) i = p.1 i by unfold affine; linarith]

end CQL.TwoMenuHistory
