module

public import CQL.OrbitWelfare.Coordinates
public import CQL.Welfare.RobustEnclosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The empirical frequency cycle surrounds the stationary frequencies

Positive menu probabilities give an invertible affine change of coordinates.
Transport the actual bounded component, including the projected equilibrium.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Cycling.Robust.Record
open Probability

def chart (θ : Θ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := actual θ
  invFun z := (1 - z.1 / θ.a, 1 - z.2 / θ.b)
  left_inv z := by
    have ha := θ.a_pos
    have hb := θ.b_pos
    ext <;> simp only [actual, Θ.X, Θ.Y] <;> field_simp <;> ring
  right_inv z := by
    have ha := θ.a_pos
    have hb := θ.b_pos
    ext <;> simp only [actual, Θ.X, Θ.Y] <;> field_simp <;> ring
  continuous_toFun := by unfold actual Θ.X Θ.Y; fun_prop
  continuous_invFun := by fun_prop

def Surrounds (L : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  p ∈ connectedComponentIn Lᶜ p ∧ Bornology.IsBounded (connectedComponentIn Lᶜ p)

theorem Surrounds.transport {L : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h : Surrounds L p)
    (f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Surrounds (f '' L) (f p) := by
  have hp := connectedComponentIn_subset Lᶜ p h.1
  have hx : f p ∈ (f '' L)ᶜ := by
    rw [← f.image_compl]
    exact mem_image_of_mem f hp
  have hc := f.symm.continuous.continuousOn.image_connectedComponentIn_subset hx
  rw [f.symm_apply_apply, f.image_symm, preimage_compl, f.preimage_image] at hc
  refine ⟨mem_connectedComponentIn hx,
    (h.2.isCompact_closure.image f.continuous).isBounded.subset ?_⟩
  intro y hy
  exact ⟨f.symm y,subset_closure (hc (by simpa only [mem_preimage,f.apply_symm_apply] using hy)),f.apply_symm_apply y⟩

variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}

theorem surrounds (K : Set Joint) (h : PeriodicLimit θ β K)
    (hv : IsSVE θ.tree β V) (hu : ∀ u, IsSVE θ.tree β u → u = V) :
    Surrounds (actual θ '' (θ.project '' K)) (actual θ (shares β V)) := by
  obtain ⟨h₁,_,h₂⟩ := projected_enclosure h hv hu
  exact Surrounds.transport (L := θ.project '' K) (p := shares β V) ⟨h₁,h₂⟩ (chart θ)

universe a i w
variable {A : Type a} {I : Type i} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [MeasurableSpace A] [MeasurableSpace I] {Ω : Type w} [MeasurableSpace Ω]
  {D : ObjectiveModel A I} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
  {X : Draws Ω A I} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Prior I} {v₀ : Valuation I} {M₂ : ℝ}

theorem observed_limits (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let z := TableRelabel.state e ∘ jointObservationState D X κ v₀ x
      subsequentialLimits (pair D e X x) =
        actual θ '' (θ.project '' subsequentialLimits z) := by
  filter_upwards [tracking rel hs,hs.compact_joint_path hm] with x ht hk
  let z := TableRelabel.state e ∘ jointObservationState D X κ v₀ x
  obtain ⟨K,hK,_,_,hy⟩ := hk
  have hc := hK.image (TableRelabel.state_continuous e)
  have hz : ∀ n, z n ∈ TableRelabel.state e '' K := fun n => mem_image_of_mem _ (hy n)
  have hf : Continuous (actual θ ∘ θ.project) := (chart θ).continuous.comp θ.continuous_project
  exact (same_limits (y := (actual θ ∘ θ.project) ∘ z) ht).trans
    ((continuous_grid_limits hc hz hf).trans (image_image (actual θ) θ.project (subsequentialLimits z)).symm)

theorem physical_enclosure (hc : RobustCycling.{a,i,w} θ β)
    (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE θ.tree β V) :
    ∀ᵐ x ∂P, let z := TableRelabel.state e ∘ jointObservationState D X κ v₀ x
      PeriodicLimit θ β (subsequentialLimits z) ∧
      subsequentialLimits (pair D e X x) = actual θ '' (θ.project '' subsequentialLimits z) ∧
      Surrounds (subsequentialLimits (pair D e X x)) (actual θ (shares β V)) := by
  filter_upwards [hc.stochastic rel hs hm, observed_limits rel hs hm] with x hg he
  obtain ⟨γ,T,hT,hd,hper,hn,hr,_⟩ := hg.original
  have hk : PeriodicLimit θ β
      (subsequentialLimits (TableRelabel.state e ∘ jointObservationState D X κ v₀ x)) :=
    ⟨γ,T,hT,hd,hper,hn,hr.symm⟩
  refine ⟨hk,he,?_⟩
  rw [he]
  exact surrounds _ hk hv (fun u hu => hc.unique.unique hu hv)

end CQL.Cycling.Robust.Record
