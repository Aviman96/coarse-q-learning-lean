module

public import CQL.TransverseEscape.Variation
public import CQL.TransverseEscape.TruncationTransfer
import Mathlib.Tactic.Linarith

/-!
# Physical conditional variation after centered truncation

December 24, Appendix A, lines 2553–2616 (physical pages 58–59).
All conditional expectations use the original history before menu
`k`. Bounds on the untruncated innovation use only the primitive
second moments. The same antitone envelope controls its square tail
and both conditional losses of the truncation.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {v : Valuation D.ActiveClass} {K : ℝ}

/-- Here `Y` and `V` are the untruncated and truncated linear images,
respectively, both defined globally. In particular these bounds cover
the increment during which the process first leaves the ball. -/
theorem physical_truncation (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE D.reducedTree β v) (he : expanding D.reducedTree β v)
    (e : plus (derivative D.reducedTree β v) ≃L[ℝ] E)
    (L : Pair D.ActiveClass → Pair D.ActiveClass →L[ℝ] E)
    (hL : Continuous L) (hK : ∀ w, ‖L w‖ ≤ K)
    (hp : ∀ u, L (stationary D.reducedTree β v) u = e (project (derivative D.reducedTree β v) u)) :
    let p := stationary D.reducedTree β v
    let W := physicalState D X κ v₀
    let U := noise D X β κ v₀
    let Z := fun k => centeredTruncation P (beforeMenu X k) (U k) (truncationLevel k)
    let Y := fun k x => L (W k x) (U k x)
    let V := fun k x => L (W k x) (Z k x)
    ∃ (r c C : ℝ) (g : ℝ → ℝ) (k₀ : ℕ),
      0 < r ∧ 0 < c ∧ 0 < C ∧ (∀ t, 0 ≤ g t) ∧ Antitone g ∧
      Tendsto g atTop (𝓝 0) ∧ ∀ k : ℕ,
      TruncationBounds P (beforeMenu X k) (beforeMenu X (k+1))
        (U k) (Z k) (Y k) (V k) (truncationLevel k) C g ∧
      (∀ᵐ x ∂P, dist (W k x) p < r → c ≤ P[fun a => ‖Y k a‖^2 | beforeMenu X k] x) ∧
      (k₀ ≤ k → ∀ᵐ x ∂P, dist (W k x) p < r →
        c ≤ P[fun a => ‖V k a‖^2 | beforeMenu X k] x) := by
  intro p W U Z Y V
  obtain ⟨r,c,C,hr,hc,hC,hv'⟩ := physical_variation h hm hv he e L hL hK hp
  obtain ⟨_,f,_,hf,hf',hf0,ht⟩ := uniform_tails h hm
  let g := fun t => 4 * f t
  have hg (t : ℝ) : f t ≤ g t := by unfold g; linarith only [hf t]
  have hg0 : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero] using hf0.const_mul 4
  have hsmall : Tendsto (fun k => K^2 * g (truncationLevel k)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (hg0.comp truncationLevel_tendsto).const_mul (K^2)
  have hc' : 0 < c/4 := by positivity
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hsmall.eventually (gt_mem_nhds hc'))
  have hK' : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let C' := 2*K + 4*C + K^2 * (4*C)
  have hk : 0 ≤ K^2 * (4*C) := by positivity
  have hC₀ : C ≤ C' := by unfold C'; linarith
  have hC₁ : 4*C ≤ C' := by unfold C'; linarith
  have hC₂ : K^2 * (4*C) ≤ C' := by unfold C'; linarith
  have hC₃ : 2*K ≤ C' := by unfold C'; linarith
  refine ⟨r,c/4,C',g,k₀,hr,hc',hC.trans_le hC₀,fun t => (hf t).trans (hg t),
    fun _ _ hab => mul_le_mul_of_nonneg_left (hf' hab) (by norm_num),hg0,fun k => ?_⟩
  obtain ⟨hu,hy,hl⟩ := hv' k
  let b := truncationLevel k
  have hb : 0 < b := truncationLevel_pos k
  let A := fun x => L (W k x)
  have ha : StronglyMeasurable[beforeMenu X k] A :=
    hL.comp_stronglyMeasurable (state_known h k).stronglyMeasurable
  have hA : ∀ x, ‖A x‖ ≤ K := fun _ => hK _
  have hmm : beforeMenu X k ≤ beforeMenu X (k+1) := h.filtration.mono (Nat.le_succ k)
  have hz := hu.truncate hmm (h.beforeMenu_le (k+1)) b
  have hV := hz.image (h.beforeMenu_le k) hmm ha hA
  obtain ⟨hd,h₂,h₁⟩ := hu.loss hmm (h.beforeMenu_le (k+1)) hb ((ht k).2 b)
  have hn := centeredTruncation_norm (m := beforeMenu X k) P (U k) hb.le
  refine ⟨⟨hu.mono hC₀,hz.mono hC₁,hy.mono hC₀,hV.mono hC₂,?_,hd,h₂,?_,hn,?_⟩,?_,?_⟩
  · intro t
    exact ((ht k).2 t).trans (.of_forall fun _ => hg t)
  · exact h₁.trans (.of_forall fun _ => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg b) (by norm_num)) hb.le)
  · filter_upwards [hn] with x hx
    calc
      ‖V k x‖ ≤ ‖A x‖ * ‖Z k x‖ := (A x).le_opNorm _
      _ ≤ K * (2 * b) := mul_le_mul (hA x) hx (norm_nonneg _) hK'
      _ = 2*K*b := by ring
      _ ≤ C'*b := mul_le_mul_of_nonneg_right hC₃ hb.le
  · filter_upwards [hl] with x hx hdist
    exact (show c/4 ≤ c by linarith).trans (hx hdist)
  · intro hk'
    exact Variation.image_lower (s := {x | dist (W k x) p < r}) (h.beforeMenu_le k) ha hA
      hu.moment hz.moment h₂ (hk₀ k hk').le hl

end CQL.TransverseEscape
