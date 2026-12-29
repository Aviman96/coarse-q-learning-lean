module

public import CQL.Welfare.OnlineSetting
public import CQL.Probability.OnlineInnovations
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional welfare from the implemented online reward

Appendix F, lines 3972–4021, PDF pp. 99–100. Successive conditioning
uses the chosen class and its actual menu, then the menu alone, and finally
the pre-menu history with its already drawn private randomization.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace CQL.OnlineWelfare

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_finite_observation {I : Type*} [Fintype I]
    {Y : Ω → I} (hY : @Measurable _ _ mΩ ⊤ Y) (f : I → ℝ) :
    Integrable (fun x => f (Y x)) P := by
  have hm : Measurable (fun x => f (Y x)) := measurable_from_top.comp hY
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ i, ‖f i‖)
  exact .of_forall fun x => Finset.single_le_sum (f := fun i => ‖f i‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ (Y x))

/-- Average the known entries of a random finite menu using its conditional atom law. -/
private theorem condExp_selected {I : Type*} [Fintype I] [DecidableEq I]
    {F : MeasurableSpace Ω} {Y : Ω → I} (hY : @Measurable _ _ mΩ ⊤ Y)
    (f q : I → Ω → ℝ) (hf : ∀ i, Measurable[F] (f i)) (hi : ∀ i, Integrable (f i) P)
    (hprob : ∀ i, P[atom Y i | F] =ᵐ[P] q i) :
    P[fun x => f (Y x) x | F] =ᵐ[P] fun x => ∑ i, q i x * f i x := by
  let g (i : I) := f i * atom Y i
  have hset (i : I) : MeasurableSet[mΩ] {x | Y x = i} := hY (t := {i}) trivial
  have hpiece (i : I) : g i = {x | Y x = i}.indicator (f i) := by
    funext x
    by_cases h : Y x = i <;> simp [g, atom, Set.indicator, h]
  have hgi (i : I) : Integrable (g i) P := hpiece i ▸ (hi i).indicator (hset i)
  have hai (i : I) : Integrable (atom Y i) P := by
    have he : atom Y i = {x | Y x = i}.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases h : Y x = i <;> simp [atom, Set.indicator, h]
    rw [he]
    exact (integrable_const _).indicator (hset i)
  have hsum : (fun x => f (Y x) x) = ∑ i, g i := by
    funext x
    simp [g, atom, Finset.sum_apply, mul_ite]
  have hh (i : I) : P[g i | F] =ᵐ[P] fun x => q i x * f i x := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hf i).stronglyMeasurable
      (hgi i) (hai i), hprob i] with x hx hq
    change P[g i | F] x = f i x * P[atom Y i | F] x at hx
    rw [hx, hq, mul_comm]
  rw [hsum]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ => hgi i) F,
    ae_all_iff.mpr hh] with x hx hq
  simpa only [Finset.sum_apply, hq] using hx

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}

namespace Process

/-- The conditional reward equals welfare of the actual pre-menu policy,
with no stationarity or convergence requirement on scores or policies. -/
theorem conditionalReward (X : Process T P) (k : ℕ) :
    P[X.reward k | X.H k] =ᵐ[P] fun x => welfare T (X.profile k x) := by
  let F := X.H k
  let _ : MeasurableSpace Ω := mΩ
  let G := afterDraw F (X.menu k)
  let _ : MeasurableSpace Ω := mΩ
  let J := afterDraw G (X.choice k)
  let _ : MeasurableSpace Ω := mΩ
  have hm : @Measurable _ _ mΩ ⊤ (X.menu k) := (X.menuNext k).mono (X.H.le _) le_rfl
  have hc : @Measurable _ _ mΩ ⊤ (X.choice k) := (X.choiceNext k).mono (X.H.le _) le_rfl
  have hg : G ≤ mΩ := sup_le (X.H.le _) hm.comap_le
  have hj : J ≤ mΩ := sup_le hg hc.comap_le
  have hmenuG : @Measurable _ _ G ⊤ (X.menu k) := Measurable.of_comap_le le_sup_right
  let cell (w : Menu T.support) (s : S) := payoff0 T w.val s
  let row (w : Menu T.support) (x : Ω) := ∑ s, (X.profile k x).val w s * cell w s
  have hp (s : S) : Measurable[G] (fun x => cell (X.menu k x) s) :=
    (measurable_from_top (f := fun w => cell w s)).comp hmenuG
  have afterMenu : P[X.reward k | G] =ᵐ[P] fun x => row (X.menu k x) x := by
    calc
      _ =ᵐ[P] P[P[X.reward k | J] | G] := (condExp_condExp_of_le le_sup_left hj).symm
      _ =ᵐ[P] P[fun x => cell (X.menu k x) (X.choice k x) | G] := condExp_congr_ae (X.rewardMean k)
      _ =ᵐ[P] _ := condExp_selected hc (fun s x => cell (X.menu k x) s)
        (fun s x => (X.profile k x).val (X.menu k x) s) hp
        (fun s => integrable_finite_observation hm (fun w => cell w s)) (X.choiceLaw k)
  have rowKnown (w : Menu T.support) : Measurable[F] (row w) :=
    Finset.measurable_fun_sum _ fun s _ => (X.profileKnown k w s).mul_const _
  have rowInt (w : Menu T.support) : Integrable (row w) P := by
    apply integrable_finsetSum
    intro s _
    have hq : Integrable (fun x => (X.profile k x).val w s) P := by
      apply Integrable.of_bound ((X.profileKnown k w s).mono (X.H.le _) le_rfl).aestronglyMeasurable 1
      exact .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((X.profile k x).nonneg w s)]
        exact (X.profile k x).le_one w s
    exact hq.mul_const _
  calc
    _ =ᵐ[P] P[P[X.reward k | G] | F] := (condExp_condExp_of_le le_sup_left hg).symm
    _ =ᵐ[P] P[fun x => row (X.menu k x) x | F] := condExp_congr_ae afterMenu
    _ =ᵐ[P] fun x => ∑ w, T.parameters.mass w * row w x :=
      condExp_selected hm row (fun w _ => T.parameters.mass w) rowKnown rowInt (X.menuLaw k)
    _ = fun x => welfare T (X.profile k x) := by
      funext x
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
        simp [(X.profile k x).of_notMem w hs]).symm

/-- Convert any almost-sure eventual upper bound on the actual policy welfare
into the two online welfare conclusions. -/
theorem bounds_of_eventual_welfare (X : Process T P) {c : ℝ}
    (h : ∀ᵐ x ∂P, ∀ᶠ k in atTop, welfare T (X.profile k x) ≤ c) : X.Bounds c := by
  filter_upwards [h, ae_all_iff.mpr (X.conditionalReward),
    Probability.onlineInnovation_strongLaw X.H X.reward X.rewardNext X.memLp X.second] with x hx hr hd
  exact Probability.online_signed_limsups (hx.mono fun k hk => (hr k).trans_le hk) hd.2

end Process
end CQL.OnlineWelfare
