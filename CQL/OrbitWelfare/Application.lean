module

public import CQL.OrbitWelfare.Variation
public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-!
# Realized cycling welfare, from prior counts to the oracle gap

December 24, lines 1183–1241 and 6268–6352. All physical laws and
initializations are quantified inside the common parameter region.
The crossing times and the selected periodic orbit can depend on the draw.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust.Record
open Probability

universe a i w

structure Outcome (θ : Θ) (β : Sensitivity) (V : Valuation Classes)
    (K : Set Joint) (b : ℕ → ℝ × ℝ) (u : ℕ → ℝ) (c oracle : ℝ) : Prop where
  equilibrium : IsSVE θ.tree β V
  value : score θ (actual θ (shares β V)) = c
  plane : subsequentialLimits b = actual θ '' (θ.project '' K)
  inside : Surrounds (subsequentialLimits b) (actual θ (shares β V))
  limits : score θ '' subsequentialLimits b = Icc (liminf u atTop) (limsup u atTop)
  cycle : ∃ (γ : ℝ → Joint) (T : ℝ), 0 < T ∧ IsJointTrajectoryOn θ.tree β γ univ ∧
    Function.Periodic γ T ∧ (∃ t s, γ t ≠ γ s) ∧ range γ = K ∧
    Crosses (score θ ∘ actual θ ∘ θ.project ∘ γ) c
  recorded : Alternates u (score θ ∘ b) c
  order : liminf u atTop < c ∧ c < limsup u atTop ∧ limsup u atTop < θ.avoid ∧ θ.avoid < oracle

variable {θ : Θ} {β : Sensitivity}
  {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
  {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
  {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ} {v : Valuation D.ActiveClass}

theorem on_path (hg : θ.Good) (hc : RobustCycling.{a,i,w} θ β)
    (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE D.reducedTree β v) :
    ∀ᵐ x ∂P, Outcome θ β (v ∘ e.symm)
      (subsequentialLimits (TableRelabel.state e ∘ jointObservationState D X κ v₀ x))
      (pair D e X x) (CQL.realizedWelfare (fun k => reward X k x))
      (welfare D.reducedTree (logitProfile D.reducedTree.support β v))
      (coarseWelfare D.reducedTree) := by
  have hV := (rel.sve_iff β v).mp hv
  filter_upwards [physical_enclosure hc rel hs hm hV, hs.welfareAccumulation hm,
    PhysicalSelection.selected hc.stochastic rel hs hm,hs.compact_joint_path hm,tracking rel hs]
    with x hE hy ho hK ht
  obtain ⟨K,hK,_,_,hz⟩ := hK
  obtain ⟨hper,he,hin⟩ := hE
  have hord := limit_order hg rel hy ho hc.unique hv
  have hl := score_image rel hy
  rw [← continuous_grid_limits hK hz (TableRelabel.state_continuous e)] at hl
  refine ⟨hV,?_,he,hin,?_,curve hper hl hord.1 hord.2.1,
    alternation rel hy ht hord.1 hord.2.1,hord⟩
  · rw [rel.logit_welfare_eq]
    exact (θ.expected_eq β (v ∘ e.symm,0)).symm
  · rw [he]
    exact hl

/-- All finite initial values and all positive priors. -/
def AllProcesses (θ : Θ) (β : Sensitivity) : Prop :=
  ∀ {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
    {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
    {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ}, TableRelabel D.reducedTree θ.tree e →
    ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
    (∃! v, IsSVE D.reducedTree β v) ∧ ∀ v, IsSVE D.reducedTree β v →
      ∀ᵐ x ∂P, Outcome θ β (v ∘ e.symm)
        (subsequentialLimits (TableRelabel.state e ∘ jointObservationState D X κ v₀ x))
        (pair D e X x) (CQL.realizedWelfare (fun k => reward X k x))
        (welfare D.reducedTree (logitProfile D.reducedTree.support β v))
        (coarseWelfare D.reducedTree)

theorem uniform :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧ AllProcesses.{a,i,w} θ β := by
  obtain ⟨U,ho,hp,b,hb,hc⟩ := uniform_cycling.{a,i,w}
  refine ⟨U ∩ {θ | θ.Good},ho.inter Θ.isOpen_good,⟨hp,Θ.good_plus⟩,b,hb,?_⟩
  intro θ hθ β hβ
  have h := hc θ hθ.1 β hβ
  refine ⟨h.unique,?_⟩
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  exact ⟨(rel.unique_sve_iff β).mpr h.unique, fun _ => on_path hθ.2 h rel hs hm⟩

/-- For any sequence of finite sensitivities, even diverging to infinity.
No independence between the experiments is needed. The extended-real
outer lower limit avoids an implicit boundedness premise. -/
theorem oracle_gap (rel : TableRelabel D.reducedTree plus.tree e)
    {B : ℕ → Sensitivity} {Y : ℕ → Draws Ω A I} {K : ℕ → Prior I} {v : ℕ → Valuation I}
    (hs : ∀ n, ObjectiveSampling D R (Y n) P (B n) (K n) (v n)) (hm : RewardMoments D R M₂) :
    plus.avoid = 19/75 ∧ coarseWelfare D.reducedTree = 7/12 ∧
    ∀ᵐ x ∂P, let u := fun n => limsup (CQL.realizedWelfare (fun k => reward (Y n) k x)) atTop
      (∀ n, u n < 19/75 ∧ 33/100 < coarseWelfare D.reducedTree - u n) ∧
      ((33/100 : ℝ) : EReal) ≤
        liminf (fun n => ((coarseWelfare D.reducedTree - u n : ℝ) : EReal)) atTop := by
  obtain ⟨ha,hc,_⟩ := plus_gap rel (hs 0) hm
  refine ⟨ha,hc,?_⟩
  filter_upwards [ae_all_iff.mpr fun n => (plus_gap rel (hs n) hm).2.2] with x hx
  refine ⟨hx, le_liminf_of_le (by isBoundedDefault) (.of_forall fun n => ?_)⟩
  exact EReal.coe_le_coe_iff.mpr (hx n).2.le

end CQL.Cycling.Robust.Record
