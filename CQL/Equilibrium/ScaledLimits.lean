module

public import CQL.Equilibrium.ScaledBranch
public import CQL.Equilibrium.Elementary
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recover a finite-sensitivity solution and a full-support limit

The score variable remains finite up to zero inverse sensitivity. Its
unit-sensitivity profile is therefore strictly positive on every incidence.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled
open Set Filter Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem profile (i : S) (y : Valuation S) {β : Sensitivity} (hβ : 0 < (β : ℝ)) :
    logitProfile H β (value i (β : ℝ)⁻¹ y) = logitProfile H 1 y := by
  have he : value i (β : ℝ)⁻¹ y = fun s => (β : ℝ)⁻¹ * y s + y i :=
    funext fun _ => add_comm _ _
  rw [he,logitProfile_add_const]
  apply Subtype.ext
  funext u s
  change logit β (fun a => (β : ℝ)⁻¹ * y a) u.val s = logit 1 y u.val s
  simp [logit,logitDenom,hβ.ne']

theorem transfer (i : S) (p : Parameters H) (y : Valuation S)
    {β : Sensitivity} (hβ : 0 < (β : ℝ))
    (he : assessment (plant p) 1 y = value i (β : ℝ)⁻¹ y) :
    IsSVE (plant p) β (value i (β : ℝ)⁻¹ y) := by
  unfold IsSVE
  funext s
  have hp : logitProfile (plant p).support β (value i (β : ℝ)⁻¹ y) =
      logitProfile (plant p).support 1 y := profile i y hβ
  unfold assessment rewardMass propensity
  rw [hp]
  exact congrFun he.symm s

def FullMix (p : Parameters H) : Prop :=
  ∃ (c : ℝ) (q : ChoiceProfile H), (∀ u : Menu H, ∀ s ∈ u.val, 0 < q.val u s) ∧
    ∀ v : Sensitivity → Valuation S, (∀ β, IsSVE (plant p) β (v β)) →
      Tendsto v atTop (𝓝 (fun _ => c)) ∧
      Tendsto (fun β => logitProfile H β (v β)) atTop (𝓝 q)

theorem mixing_of_scores (p : Parameters H) (i : S) (b : Ambient H → Valuation S)
    (h : ∀ᶠ ε in 𝓝 (0:ℝ), Solves i b (p,ε))
    (hu : ∀ β, ∃! v, IsSVE (plant p) β v) : FullMix p := by
  let k := fun ε : ℝ => data (p,ε)
  let y := b (k 0)
  refine ⟨y i,logitProfile H 1 y,fun u s hs => (logit_pos_iff 1 y u.val s).mpr hs,?_⟩
  intro v hv
  have hb : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  let e := fun β : Sensitivity => (β : ℝ)⁻¹
  have he : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb
  have hc : Continuous k := data_continuous.comp (continuous_const.prodMk continuous_id')
  let u := fun β : Sensitivity => b (k (e β))
  have hy : Tendsto u atTop (𝓝 y) := (h.self_of_nhds.1.continuousAt.tendsto.comp
    (hc.tendsto 0)).comp he
  have heq : ∀ᶠ β in atTop, v β = value i (e β) (u β) := by
    filter_upwards [hb.eventually (eventually_gt_atTop (0:ℝ)),he.eventually h] with β hβ hh
    exact (hu β).unique (hv β) (transfer i p (u β) hβ hh.2)
  constructor
  · have hh := (((intercept i).continuous.tendsto y).comp hy).add (he.smul hy)
    rw [zero_smul,add_zero] at hh
    exact hh.congr' (heq.mono fun _ he' => he'.symm)
  · have hh := (continuous_logitProfile_joint H).tendsto (y,1)
    have hq : Tendsto (fun β => logitProfile H 1 (u β)) atTop (𝓝 (logitProfile H 1 y)) :=
      hh.comp (hy.prodMk_nhds tendsto_const_nhds)
    apply hq.congr'
    filter_upwards [hb.eventually (eventually_gt_atTop (0:ℝ)),heq] with β hβ hval
    rw [hval]
    exact (profile i (u β) hβ).symm

theorem full_mixing_near (p : Parameters H) (i : S) (y : Valuation S)
    (hy : assessment (plant p) 1 y = intercept i y) (hr : Regular p i y) :
    ∀ᶠ q in 𝓝 p, (∀ β, ∃! v, IsSVE (plant q) β v) → FullMix q := by
  obtain ⟨b,_,_,hb⟩ := analytic_scores p i y hy hr
  obtain ⟨V,hV,U,hU,hs⟩ := mem_nhds_prod_iff.mp hb
  filter_upwards [hV] with q hq huniq
  apply mixing_of_scores q i b _ huniq
  filter_upwards [hU] with ε hε
  exact hs ⟨hq,hε⟩

end CQL.Scaled
