module

public import CQL.Examples.RobustFocusDerivative
public import CQL.Dynamics.OneClassConvergence
public import CQL.Dynamics.ForwardExistence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The two valuation gaps of normalized learning

December 24, E.10.1, pp. 101–102, (E.26), lines 5675–5730. At an
arbitrary valuation the probabilities in the gap field are the current
binary choice probabilities. The joint planar field uses filtered shares.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

/-- B minus A and C minus A, in that order. -/
def gaps : Valuation Classes →L[ℝ] (ℝ × ℝ) :=
  let e (i : Classes) := (ContinuousLinearMap.proj i : Valuation Classes →L[ℝ] ℝ)
  (e 1 - e 0).prod (e 2 - e 0)

theorem gaps_apply (V : Valuation Classes) : gaps V = (V 1 - V 0, V 2 - V 0) := rfl

/-- Inverse coordinate change, with the A coordinate supplied separately. -/
def fromGaps (a : ℝ) (g : ℝ × ℝ) : Valuation Classes := ![a, a + g.1, a + g.2]

@[simp] theorem fromGaps_zero (a : ℝ) (g : ℝ × ℝ) : fromGaps a g 0 = a := rfl

@[simp] theorem gaps_fromGaps (a : ℝ) (g : ℝ × ℝ) : gaps (fromGaps a g) = g := by
  simp [gaps_apply, fromGaps]

@[simp] theorem fromGaps_gaps (V : Valuation Classes) : fromGaps (V 0) (gaps V) = V := by
  funext i
  fin_cases i <;> simp [gaps_apply, fromGaps]

theorem continuous_fromGaps : Continuous (fun x : ℝ × ℝ × ℝ => fromGaps x.1 x.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [fromGaps] <;> fun_prop

theorem gaps_eq_iff (V W : Valuation Classes) :
    gaps V = gaps W ↔ ∃ d : ℝ, V = fun i => W i + d := by
  constructor
  · intro h
    refine ⟨V 0 - W 0, ?_⟩
    rw [gaps_apply, gaps_apply, Prod.mk.injEq] at h
    funext i
    fin_cases i <;> dsimp <;> linarith
  · rintro ⟨d,rfl⟩
    simp [gaps_apply]

/-- Current A and C choice probabilities as functions only of the two gaps. -/
def gapChoices (β : Sensitivity) (g : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sigmoid ((β : ℝ) * -g.1), Real.sigmoid ((β : ℝ) * (g.2 - g.1)))

theorem gapChoices_gaps (β : Sensitivity) (V : Valuation Classes) :
    gapChoices β (gaps V) = shares β V := by
  simp [gapChoices, gaps_apply, shares]

theorem gapChoices_mem (β : Sensitivity) (g : ℝ × ℝ) : gapChoices β g ∈ Square :=
  ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

theorem analyticAt_gapChoices (β : Sensitivity) (g : ℝ × ℝ) :
    AnalyticAt ℝ (gapChoices β) g := by
  have hq : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1) g := analyticAt_fst
  have hr : AnalyticAt ℝ (fun x : ℝ × ℝ => x.2) g := analyticAt_snd
  unfold gapChoices
  fun_prop

namespace Θ

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes} {g p : ℝ × ℝ}

/-- The map K in the direct Jacobian comparison. -/
def targetGaps (p : ℝ × ℝ) : ℝ × ℝ := (θ.B p.1 p.2 - θ.u, θ.C p.2 - θ.u)

/-- Equation (E.26) on all of ℝ². -/
def gapField (β : Sensitivity) (g : ℝ × ℝ) : ℝ × ℝ := θ.targetGaps (gapChoices β g) - g

theorem targetGaps_eq (p : ℝ × ℝ) : θ.targetGaps p = gaps (θ.values p) := rfl

theorem field_eq_gapChoices (β : Sensitivity) (p : ℝ × ℝ) :
    θ.field β p = gapChoices β (θ.targetGaps p) - p := by
  rw [θ.targetGaps_eq, gapChoices_gaps]
  rfl

theorem target_derivative_signs (hw : θ.w < θ.v) (ht : θ.t < θ.z) (hp : p ∈ Square) :
    HasDerivAt (fun q => θ.B q p.2) (θ.Bq p) p.1 ∧ θ.Bq p < 0 ∧
    HasDerivAt θ.C (θ.Cr p) p.2 ∧ 0 < θ.Cr p := by
  have hd := add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2)
  have hc := add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb := (θ.hasFDerivAt_B hp).comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))
    simpa [Function.comp_def, qProj, rProj] using hb
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos
      (mul_pos (mul_pos θ.a_pos (sub_pos.mpr hw)) (θ.Y_pos hp.2.2))) (sq_pos_of_pos hd)
  · have hz := (θ.hasFDerivAt_C hp).comp_hasDerivAt p.2
      ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' p.2))
    simpa [Function.comp_def, rProj] using hz
  · exact div_pos (mul_pos (mul_pos θ.b_pos θ.c_pos) (sub_pos.mpr ht)) (sq_pos_of_pos hc)

theorem analyticAt_targetGaps (hp : p ∈ Square) : AnalyticAt ℝ θ.targetGaps p := by
  have hd := (add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2)).ne'
  have hc := (add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)).ne'
  have hq : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1) p := analyticAt_fst
  have hr : AnalyticAt ℝ (fun x : ℝ × ℝ => x.2) p := analyticAt_snd
  have hB : AnalyticAt ℝ (fun x : ℝ × ℝ => θ.B x.1 x.2) p := by
    unfold B X Y
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) hd
  have hC : AnalyticAt ℝ (fun x : ℝ × ℝ => θ.C x.2) p := by
    unfold C
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) hc
  unfold targetGaps
  fun_prop

theorem analyticOnNhd_gapField (β : Sensitivity) :
    AnalyticOnNhd ℝ (θ.gapField β) univ := by
  intro g _
  exact ((θ.analyticAt_targetGaps (gapChoices_mem β g)).comp
    (analyticAt_gapChoices β g)).fun_sub analyticAt_id

theorem drift_coordinates (β : Sensitivity) (V : Valuation Classes) :
    gaps (normalizedDrift θ.tree β V) = θ.gapField β (gaps V) ∧
    normalizedDrift θ.tree β V 0 = θ.u - V 0 := by
  rw [normalizedDrift, θ.assessment_eq, map_sub, gapField, gapChoices_gaps]
  exact ⟨rfl, rfl⟩

theorem sve_iff_gap_zero (β : Sensitivity) (V : Valuation Classes) :
    IsSVE θ.tree β V ↔ θ.gapField β (gaps V) = 0 ∧ V 0 = θ.u := by
  rw [θ.sve_iff, gapField, gapChoices_gaps, θ.targetGaps_eq, sub_eq_zero]
  constructor
  · intro h
    exact ⟨congrArg gaps h.symm, congrFun h 0⟩
  · rintro ⟨hg,ha⟩
    calc
      V = fromGaps (V 0) (gaps V) := (fromGaps_gaps V).symm
      _ = fromGaps (θ.values (shares β V) 0) (gaps (θ.values (shares β V))) := by
        rw [← hg, ha]
        rfl
      _ = _ := fromGaps_gaps _

theorem gap_zero_iff (β : Sensitivity) (g : ℝ × ℝ) :
    θ.gapField β g = 0 ↔ IsSVE θ.tree β (fromGaps θ.u g) := by
  simp [θ.sve_iff_gap_zero]

theorem unique_gap_zero (hV : IsSVE θ.tree β V)
    (hu : ∀ W, IsSVE θ.tree β W → W = V) (g : ℝ × ℝ) :
    θ.gapField β g = 0 ↔ g = gaps V := by
  constructor
  · intro hg
    simpa using congrArg gaps (hu _ ((θ.gap_zero_iff β g).mp hg))
  · rintro rfl
    exact ((θ.sve_iff_gap_zero β V).mp hV).1

end Θ

end CQL.Cycling.Robust
