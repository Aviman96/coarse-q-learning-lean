module

public import CQL.Equilibrium.ScaledEquation
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# An analytic full-mixing branch in scaled scores

One ambient function covers an open neighborhood of probability and
payoff tables, including the zero inverse-sensitivity slice.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled
open Set Filter Regularity.Continuation
open scoped Topology ContDiff
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def Regular (p : Parameters H) (i : S) (y : Valuation S) : Prop :=
  (fderiv ℝ (assessment (plant p) 1) y - intercept i).IsInvertible

def Solves (i : S) (b : Ambient H → Valuation S) (x : Parameters H × ℝ) : Prop :=
  AnalyticAt ℝ b (data x) ∧ assessment (plant x.1) 1 (b (data x)) = value i x.2 (b (data x))

theorem analytic_scores (p : Parameters H) (i : S) (y : Valuation S)
    (hy : assessment (plant p) 1 y = intercept i y) (hr : Regular p i y) :
    ∃ b : Ambient H → Valuation S, b (data (p,0)) = y ∧
      AnalyticAt ℝ b (data (p,0)) ∧ ∀ᶠ x in 𝓝 (p,(0:ℝ)), Solves i b x := by
  have ha : ContDiffAt ℝ ω (equation i) (data (p,0),y) :=
    (equation_analytic i p y).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ (equation i) (data (p,0),y) ∘L .inr ℝ (Ambient H) (Valuation S)).IsInvertible := by
    rw [equation_derivative]
    exact hr
  let b := ha.implicitFunction hn hi
  have hb : b (data (p,0)) = y := ha.implicitFunction_apply_self hn hi
  have han : AnalyticAt ℝ b (data (p,0)) := (ha.contDiffAt_implicitFunction hn hi).analyticAt
  have hdata := data_continuous.tendsto (p,(0:ℝ))
  have ht : Tendsto (fun x => (data x, b (data x))) (𝓝 (p,(0:ℝ))) (𝓝 (data (p,0),y)) := by
    rw [← hb]
    exact hdata.prodMk_nhds (han.continuousAt.tendsto.comp hdata)
  refine ⟨b,hb,han,?_⟩
  filter_upwards [hdata.eventually han.eventually_analyticAt,
    ht.eventually (ha.eventually_apply_eq_iff_implicitFunction hn hi)] with x he hh
  have hsol : equation i (data x,b (data x)) = equation i (data (p,0),y) := hh.mpr rfl
  rw [equation_data, equation_data,hy,show value i 0 y = intercept i y by simp [value],
    sub_self,sub_eq_zero] at hsol
  exact ⟨he,hsol⟩

end CQL.Scaled
