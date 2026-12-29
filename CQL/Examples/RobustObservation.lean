module

public import CQL.Examples.RobustForward
public import CQL.Welfare.RobustComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detecting distinct joint limit points in valuations and choice probabilities

December 24, Main Theorem 7(iii) and E.2, pp. 26–27 and 96–98.
Strict valuation and choice identifiability on the limit set needs
no smooth classification of the orbit. The positive sensitivity
hypothesis is used only for the choice assertion.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace CQL.Cycling.Robust

namespace Θ
variable (θ : Θ) {β : Sensitivity} {K : Set Joint}

/-- Strict slopes in the two coordinates, expressed by the exact finite
differences of the two balance equations. -/
theorem values_injOn (hv : θ.w < θ.v) (hz : θ.t < θ.z) : InjOn θ.values Square := by
  intro p hp q hq h
  have he : θ.B p.1 p.2 = θ.B q.1 q.2 := congrFun h 1
  have hf : θ.C p.2 = θ.C q.2 := congrFun h 2
  have hC : θ.C p.2 < θ.z := by
    apply (div_lt_iff₀ (add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1))).mpr
    linarith [mul_lt_mul_of_pos_left hz θ.c_pos]
  have hB : θ.B p.1 p.2 < θ.v := by
    apply (div_lt_iff₀ (add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2))).mpr
    linarith [mul_lt_mul_of_pos_right hv (θ.Y_pos hp.2.2)]
  have hc := θ.C_difference hp hq
  rw [← hf, sub_self, zero_mul] at hc
  have hr := sub_eq_zero.mp <| (mul_eq_zero.mp hc).resolve_left
    (mul_pos θ.b_pos (sub_pos.mpr hC)).ne'
  have hb := θ.B_difference hp hq
  rw [← he, sub_self, zero_mul, ← hr, sub_self, mul_zero, add_zero] at hb
  exact Prod.ext (sub_eq_zero.mp <| (mul_eq_zero.mp hb).resolve_left
    (mul_pos θ.a_pos (sub_pos.mpr hB)).ne') hr

theorem limit_values_injOn (hv : θ.w < θ.v) (hz : θ.t < θ.z)
    (hk : HasCompactJointOrbits θ.tree β K) : InjOn Prod.fst K := by
  intro p hp q hq he
  apply θ.project_injOn hk hp hq
  apply θ.values_injOn hv hz (θ.project_mem hk hp) (θ.project_mem hk hq)
  rw [θ.values_project hk hp, θ.values_project hk hq]
  exact he

/-- At positive sensitivity even the menu-averaged class probabilities
recover the ordered pair of binary probabilities. The payoff of A fixes
the common location of all three scores on the limit set. -/
theorem limit_propensity_injOn (hv : θ.w < θ.v) (hz : θ.t < θ.z) (hb : 0 < β)
    (hk : HasCompactJointOrbits θ.tree β K) :
    InjOn (fun p : Joint => propensity θ.tree β p.1) K := by
  intro p hp q hq he
  apply θ.limit_values_injOn hv hz hk hp hq
  change propensity θ.tree β p.1 = propensity θ.tree β q.1 at he
  rw [θ.propensity_eq, θ.propensity_eq] at he
  have hr : (shares β p.1).2 = (shares β q.1).2 :=
    mul_left_cancel₀ θ.b_pos.ne' (add_left_cancel (congrFun he 2))
  have hs : (shares β p.1).1 = (shares β q.1).1 :=
    mul_left_cancel₀ θ.a_pos.ne' (congrFun he 0)
  rw [← θ.values_project hk hp, ← θ.values_project hk hq] at hr hs ⊢
  let u := θ.project p
  let v := θ.project q
  have hβ : (β : ℝ) ≠ 0 := (show 0 < (β : ℝ) from hb).ne'
  have h₁ : θ.u - θ.B u.1 u.2 = θ.u - θ.B v.1 v.2 :=
    mul_left_cancel₀ hβ (Real.sigmoid_strictMono.injective hs)
  have h₂ : θ.C u.2 - θ.B u.1 u.2 = θ.C v.2 - θ.B v.1 v.2 :=
    mul_left_cancel₀ hβ (Real.sigmoid_strictMono.injective hr)
  have hB := sub_right_inj.mp h₁
  have hC : θ.C u.2 = θ.C v.2 := sub_left_inj.mp (hB ▸ h₂)
  change θ.values u = θ.values v
  rw [values, values, hB, hC]

end Θ

variable {S : Type*} [Fintype S] [DecidableEq S]
  {θ : Θ} {β : Sensitivity} {U : ReducedTree S} {e : S ≃ Classes}
  {K : Set (Valuation S × Valuation S)} {y : ℕ → Valuation S × Valuation S}

theorem relabeled_propensity_injOn (h : TableRelabel U θ.tree e)
    (hv : θ.w < θ.v) (hz : θ.t < θ.z) (hb : 0 < β)
    (hk : HasCompactJointOrbits U β K) :
    InjOn (fun p : Valuation S × Valuation S => propensity U β p.1) K := by
  intro p hp q hq he
  apply TableRelabel.state_injective e
  apply θ.limit_propensity_injOn hv hz hb (h.compact_orbits hk)
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  funext i
  obtain ⟨s,rfl⟩ := e.surjective i
  exact (h.propensity_eq β p.1 s).trans ((congrFun he s).trans (h.propensity_eq β q.1 s).symm)

private theorem no_limit_of_pair {E F : Type*} [MetricSpace E] [TopologicalSpace F]
    [T2Space F] {z : ℕ → E} {f : E → F} (hf : Continuous f)
    (hi : InjOn f (subsequentialLimits z)) (hne : (subsequentialLimits z).Nontrivial) :
    ¬ ∃ c, Tendsto (f ∘ z) atTop (𝓝 c) := by
  rintro ⟨c,hc⟩
  obtain ⟨p,hp,q,hq,hpq⟩ := hne
  have eq (a : E) (ha : a ∈ subsequentialLimits z) : f a = c := by
    obtain ⟨j,hj,h⟩ := ha
    exact tendsto_nhds_unique ((hf.tendsto a).comp h) (hc.comp hj.tendsto_atTop)
  exact hpq (hi hp hq ((eq p hp).trans (eq q hq).symm))

/-- The asserted nonconvergence concerns the actual valuations and full
profile on supported class menus. Marginal propensities also fail to
converge. This does not imply variation in the singleton menu. -/
def ObservableVariation (U : ReducedTree S) (β : Sensitivity)
    (y : ℕ → Valuation S × Valuation S) : Prop :=
  (¬ ∃ v, Tendsto (fun n => (y n).1) atTop (𝓝 v)) ∧
  (¬ ∃ q, Tendsto (fun n => logitProfile U.support β (y n).1) atTop (𝓝 q)) ∧
  (¬ ∃ p, Tendsto (fun n => propensity U β (y n).1) atTop (𝓝 p))

theorem observable_variation (h : TableRelabel U θ.tree e)
    (hv : θ.w < θ.v) (hz : θ.t < θ.z) (hb : 0 < β)
    (hk : HasCompactJointOrbits U β (subsequentialLimits y))
    (hne : (subsequentialLimits y).Nontrivial) :
    ObservableVariation U β y := by
  have hi := relabeled_propensity_injOn h hv hz hb hk
  have hQ : Continuous (fun p : Valuation S × Valuation S => logitProfile U.support β p.1) :=
    (continuous_logitProfile_joint U.support).comp (continuous_fst.prodMk continuous_const)
  have hP : Continuous (fun p : Valuation S × Valuation S => propensity U β p.1) :=
    continuous_pi fun i => (continuous_selectionMass_profile U i).comp hQ
  exact ⟨no_limit_of_pair continuous_fst (fun _ hp _ hq he =>
    hi hp hq (congrArg (propensity U β) he)) hne,
    no_limit_of_pair hQ (fun _ hp _ hq he =>
      hi hp hq (congrArg (selectionMass U) he)) hne, no_limit_of_pair (z := y) hP hi hne⟩

end CQL.Cycling.Robust
