module

public import CQL.Welfare.OnlineReward
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.NormNum

/-!
# Conditional probabilities of the actual menu and choice

Condition on the realized menu before integrating out the menu draw.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace CQL.ScoreBoundaries
open OnlineWelfare

variable {Ω S : Type*} [Fintype S] [DecidableEq S] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {T : ReducedTree S} (X : Process T P)

def observed (m : Menu T.support) (s : S) (k : ℕ) (x : Ω) : ℝ :=
  if X.menu k x = m ∧ X.choice k x = s then 1 else 0

theorem observed_next (m : Menu T.support) (s : S) (k : ℕ) :
    Measurable[X.H (k+1)] (observed X m s k) :=
  Measurable.ite (((X.menuNext k) (t := {m}) trivial).inter
    ((X.choiceNext k) (t := {s}) trivial)) measurable_const measurable_const

variable [IsProbabilityMeasure P]

theorem observed_lp (m : Menu T.support) (s : S) (k : ℕ) :
    MemLp (observed X m s k) 2 P :=
  MemLp.of_bound ((observed_next X m s k).mono (X.H.le _) le_rfl).aestronglyMeasurable 1
    (.of_forall fun x => by unfold observed; split <;> norm_num)

private theorem atom_int {I : Type*} [DecidableEq I] {Y : Ω → I}
    (hY : @Measurable _ _ mΩ ⊤ Y) (i : I) : Integrable (atom Y i) P :=
  Integrable.of_bound (Measurable.ite (hY (t := {i}) trivial)
    measurable_const measurable_const).aestronglyMeasurable 1
    (.of_forall fun x => by unfold atom; split <;> norm_num)

theorem conditional_pair (m : Menu T.support) (s : S) (k : ℕ) :
    P[observed X m s k | X.H k] =ᵐ[P]
      fun x => (X.profile k x).val m s * T.parameters.mass m := by
  let G := afterDraw (X.H k) (X.menu k)
  let _ : MeasurableSpace Ω := mΩ
  let q (x : Ω) := (X.profile k x).val m s
  have hm : @Measurable _ _ mΩ ⊤ (X.menu k) := (X.menuNext k).mono (X.H.le _) le_rfl
  have hc : @Measurable _ _ mΩ ⊤ (X.choice k) := (X.choiceNext k).mono (X.H.le _) le_rfl
  have hg : G ≤ mΩ := sup_le (X.H.le _) hm.comap_le
  have hmenu : @Measurable _ _ G ⊤ (X.menu k) := Measurable.of_comap_le le_sup_right
  have ha : Measurable[G] (atom (X.menu k) m) :=
    Measurable.ite (hmenu (t := {m}) trivial) measurable_const measurable_const
  have he : observed X m s k = atom (X.menu k) m * atom (X.choice k) s := by
    funext x
    by_cases h : X.menu k x = m <;> simp [observed, atom, h]
  have hi : Integrable (atom (X.menu k) m * atom (X.choice k) s) P :=
    he ▸ (observed_lp X m s k).integrable (by norm_num)
  have hq : Measurable[X.H k] q := X.profileKnown k m s
  have hprod : Integrable (q * atom (X.menu k) m) P := by
    have hme : Measurable (q * atom (X.menu k) m) :=
      (hq.mono (X.H.le _) le_rfl).mul (ha.mono hg le_rfl)
    apply Integrable.of_bound hme.aestronglyMeasurable 1
    refine .of_forall fun x => ?_
    have hle : |q x| ≤ 1 := by
      rw [abs_of_nonneg ((X.profile k x).nonneg m s)]
      exact (X.profile k x).le_one m s
    by_cases h : X.menu k x = m <;> simp [atom, h, hle]
  have hgcond : P[observed X m s k | G] =ᵐ[P] q * atom (X.menu k) m := by
    rw [he]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hi
      (atom_int hc s), X.choiceLaw k s] with x hx hch
    rw [hx, Pi.mul_apply, Pi.mul_apply, hch]
    by_cases h : X.menu k x = m <;> simp [q, atom, h]
  calc
    _ =ᵐ[P] P[P[observed X m s k | G] | X.H k] := (condExp_condExp_of_le le_sup_left hg).symm
    _ =ᵐ[P] P[q * atom (X.menu k) m | X.H k] := condExp_congr_ae hgcond
    _ =ᵐ[P] _ := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hq.stronglyMeasurable hprod
        (atom_int hm m), X.menuLaw k m] with x hx hme
      rw [hx, Pi.mul_apply, hme]

end CQL.ScoreBoundaries
