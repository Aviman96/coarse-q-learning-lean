module

public import CQL.Welfare.RobustCeiling
public import CQL.Math.PlanarSeparation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Strict comparison with equilibrium on the selected orbit

December 24, lines 6296–6318. A nonconstant periodic joint orbit in a
compact invariant set is projected to the open square. A segment argument
for the reduced field supplies both sides of the comparison. The conclusion
uses uniqueness, but neither spectral information nor stability of the orbit.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL.Cycling.Robust

/-- The nonconstant periodic conclusion needed of a harmonic joint limit set.
The period and the particular orbit may depend on the realized path. -/
def PeriodicLimit (θ : Θ) (β : Sensitivity) (K : Set Joint) : Prop :=
  ∃ (γ : ℝ → Joint) (T : ℝ), 0 < T ∧ IsJointTrajectoryOn θ.tree β γ univ ∧
    Function.Periodic γ T ∧ (∃ t s, γ t ≠ γ s) ∧ range γ = K

theorem square_convex : Convex ℝ Square := (convex_Ioo _ _).prod (convex_Ioo _ _)

namespace Θ

variable (θ : Θ) {β : Sensitivity} {K : Set Joint} {V : Valuation Classes}

theorem field_lipschitz (β : Sensitivity) : LocallyLipschitzOn Square (θ.field β) := by
  apply ContDiffOn.locallyLipschitzOn square_convex
  intro x hx
  have hB := add_pos (θ.X_pos hx.1.2) (θ.Y_pos hx.2.2)
  have hC := add_pos θ.c_pos (mul_pos θ.b_pos hx.2.1)
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ 1
    (fun p : ℝ × ℝ =>
      ((1 + Real.exp (-(β * (θ.u - θ.B p.1 p.2))))⁻¹ - p.1,
       (1 + Real.exp (-(β * (θ.C p.2 - θ.B p.1 p.2))))⁻¹ - p.2)) x
  unfold B C X Y
  fun_prop (disch := first | exact hB.ne' | exact hC.ne' | positivity)

theorem eq_shares_of_zero (hu : ∀ V', IsSVE θ.tree β V' → V' = V)
    {p : ℝ × ℝ} (hz : θ.field β p = 0) : p = shares β V := by
  have h := (θ.field_eq_zero_iff β p).mp hz
  rw [hu _ (θ.sve_of_zero hz)] at h
  exact h.symm

/-- The probability and payoff filters need not agree away from the steady state. -/
theorem periodic_straddle (hd : θ.u < θ.v) (hk : HasCompactJointOrbits θ.tree β K)
    (hper : PeriodicLimit θ β K) (hv : IsSVE θ.tree β V)
    (hu : ∀ V', IsSVE θ.tree β V' → V' = V) :
    (∃ x ∈ K, welfareStatistic x < welfare θ.tree (logitProfile support β V)) ∧
      ∃ y ∈ K, welfare θ.tree (logitProfile support β V) < welfareStatistic y := by
  obtain ⟨γ,T,hT,hγ,hperiod,hne,hL⟩ := hper
  have hK (s : ℝ) : γ s ∈ K := hL ▸ mem_range_self s
  have hn : ∃ t s, (θ.project ∘ γ) t ≠ (θ.project ∘ γ) s := by
    obtain ⟨t,s,hts⟩ := hne
    exact ⟨t,s, fun he => hts (θ.project_injOn hk (hK t) (hK s) he)⟩
  have hstat : θ.H (shares β V) = welfare θ.tree (logitProfile support β V) := by
    have he := θ.expected_eq β (θ.values (shares β V), θ.freq (shares β V))
    rw [← (θ.sve_iff β V).mp hv] at he
    exact he.symm
  have h1 : θ.d ≠ 0 := (sub_pos.mpr hd).ne'
  obtain ⟨⟨t,ht⟩,s,hs⟩ := periodic_planar_affine_straddle
    (isOpen_Ioo.prod isOpen_Ioo) square_convex (θ.field_lipschitz β)
    (γ := θ.project ∘ γ) (fun u => θ.project_mem hk (hK u)) (θ.field_deriv hk hγ hK)
    hT (fun u => congrArg θ.project (hperiod u)) hn (shares_mem β V)
    (fun _ _ hz => θ.eq_shares_of_zero hu hz) θ.H_affine
    (Or.inl (neg_ne_zero.mpr (mul_ne_zero θ.a_pos.ne' h1)))
  refine ⟨⟨γ t, hK t, ?_⟩, γ s, hK s, ?_⟩
  · rw [θ.welfare_eq hk (hK t), ← hstat]
    exact ht
  · rw [θ.welfare_eq hk (hK s), ← hstat]
    exact hs

end Θ

end CQL.Cycling.Robust
