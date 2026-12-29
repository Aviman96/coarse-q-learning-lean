module

public import CQL.FoldIndex.Persistence
import Mathlib.Analysis.Analytic.Constructions

/-!
# Matching the two slices

Two equations agree at the base state for all nearby parameters and
at the base parameter for all nearby states. The empty side of a fold
in one equation is then also empty for the other. The proof uses
the original inverse chart, even when the second equation uses an
entirely different primitive.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H K : E × ℝ → E} {p : E × ℝ}
    {g : E × ℝ → E × ℝ} {x : ℝ → E × ℝ}

variable [FiniteDimensional ℝ E]

theorem matching (c : IsCramerChart H p g x)
    (ha : AnalyticAt ℝ H p) (hz : H p = 0) (hd : stateDet H p = 0)
    (hk : AnalyticAt ℝ K p)
    (hh : ∀ᶠ v in 𝓝 p.1, K (v,p.2) = H (v,p.2))
    (hv : ∀ᶠ t in 𝓝 p.2, K (p.1,t) = H (p.1,t)) :
    Vacant K p (foldJacobian H p) := by
  let F : E × ℝ → E × ℝ := fun y => (K y,stateDet H y)
  have he : F p = 0 := Prod.ext (hh.self_of_nhds.trans hz) hd
  have hf : AnalyticAt ℝ F p := hk.prod (analyticAt_stateDet ha)
  have hg : AnalyticAt ℝ g (F p) := by rw [he]; exact c.inverse_analytic
  let W := g ∘ F
  have hw : AnalyticAt ℝ W p := hg.comp hf
  have hp : W p = p := by simp only [W,Function.comp_apply,he,c.inverse_zero]
  have hw' : Tendsto W (𝓝 p) (𝓝 p) := by simpa only [hp] using hw.continuousAt.tendsto
  have hs : Vacant H p (foldJacobian H p) := vacant c ha hd
  have h₁ : ∀ᶠ v in 𝓝 p.1, (W (v,p.2)).2 = p.2 := by
    have hu : Tendsto (fun v => (v,p.2)) (𝓝 p.1) (𝓝 p) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hh,hu.eventually c.left_inverse] with v h h'
    change (g (K (v,p.2),stateDet H (v,p.2))).2 = p.2
    rw [h]
    have eq := congrArg Prod.snd h'
    exact eq
  have h₂ : ∀ᶠ t in 𝓝 p.2, (W (p.1,t)).2 = t := by
    have hu : Tendsto (fun t => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hv,hu.eventually c.left_inverse] with t h h'
    change (g (K (p.1,t),stateDet H (p.1,t))).2 = t
    rw [h]
    exact congrArg Prod.snd h'
  have ht : Tendsto F (𝓝 p) (𝓝 0) := by simpa only [he] using hf.continuousAt.tendsto
  have hδ := vertical_side (analyticAt_snd.comp hw) h₁ h₂ (foldJacobian H p)
  filter_upwards [hw'.eventually hs,hδ,ht.eventually c.right_inverse] with y h h' hf' hn hk'
  exact h (h' hn) ((congrArg Prod.fst hf').trans hk')

theorem match_removes (c : IsCramerChart H p g x)
    (ha : AnalyticAt ℝ H p) (hz : H p = 0) (hd : stateDet H p = 0)
    (hk : AnalyticAt ℝ K p)
    (hh : ∀ᶠ v in 𝓝 p.1, K (v,p.2) = H (v,p.2))
    (hv : ∀ᶠ t in 𝓝 p.2, K (p.1,t) = H (p.1,t)) :
    ¬ Persists K p := by
  apply (matching c ha hz hd hk hh hv).removes
  simpa only [c.at_zero] using c.jacobian_ne.self_of_nhds

end CQL.FoldIndex
