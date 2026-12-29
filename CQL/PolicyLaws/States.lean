module

public import CQL.PolicyLaws.Observations
public import CQL.Prominence.PhysicalStateSales
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# State draws and brand purchases

The physical menu identifies the product state, even on a date when
the consumer buys the competitor or the outside option. Only the joint
event of the state and a brand purchase identifies the purchased product.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.Prominence.PolicyLaw
open Probability

theorem classes_active (s : State) :
    s ∈ (physical initial).activeLabels ∧ s ∈ (physical sparse).activeLabels := by
  constructor <;> apply (Physical.active market _ _ _).mpr <;> right <;>
    norm_num [frequency, initial, sparse, mean, Fin.sum_univ_three]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Draws Ω ProductArm State} {p : Rule 3}

def stateEvent (X : Draws Ω ProductArm State) (k : ℕ) (i : Fin 3) : Set Ω :=
  {x | X.menu k x = Physical.promoted i} ∪ {x | X.menu k x = Physical.competitive i}

theorem state_probabilities (h : Samples p X P) (k : ℕ) (i : Fin 3) :
    P.real {x | X.menu k x = Physical.promoted i} = promotedStateMass p i ∧
    P.real {x | X.menu k x = Physical.competitive i} = competitiveStateMass p i ∧
    P.real (stateEvent X k i) = 1/3 := by
  unfold Samples at h
  have mass (m : PhysicalMenu ProductArm) :
      P.real {x | X.menu k x = m} = Physical.menuMass p m := by
    change (P ((X.menu k) ⁻¹' {m})).toReal = _
    rw [← Measure.map_apply (h.menuMeasurable k) (measurableSet_singleton m), (h.menuLaw k).map_eq,
      physicalMenuLaw_singleton, ENNReal.toReal_ofReal ((physical p).mass_nonneg m)]
    rfl
  have hd : Disjoint {x | X.menu k x = Physical.promoted i} {x | X.menu k x = Physical.competitive i} := by
    refine Set.disjoint_left.mpr fun x hp hc => ?_
    have he : Physical.promoted i = Physical.competitive i := Eq.trans (Eq.symm hp) hc
    exact promotedMenu_ne_univ ((Physical.promoted_image i).symm.trans
      ((congrArg (fun m : PhysicalMenu ProductArm => m.val.image Physical.classOf) he).trans
        (Physical.competitive_image i)))
  have hp := (mass _).trans (Physical.menuMass_rows p i).1
  have hc := (mass _).trans (Physical.menuMass_rows p i).2
  refine ⟨hp, hc, ?_⟩
  rw [stateEvent, measureReal_union hd (h.menuMeasurable k (measurableSet_singleton _)), hp, hc]
  simpa only [promotedStateMass, competitiveStateMass, Nat.cast_ofNat] using stateMass_sum p i

private theorem product_iff {m : PhysicalMenu ProductArm} {a : ProductArm} {s : State} (i : Fin 3)
    (hm : 0 < Physical.menuMass p m) (ha : a ∈ representatives Physical.classOf m s) :
    a = .inl i ↔ (m = Physical.promoted i ∨ m = Physical.competitive i) ∧ s = 0 := by
  rw [representatives, Finset.mem_filter] at ha
  obtain ⟨ha,rfl⟩ := ha
  constructor
  · rintro rfl
    refine ⟨?_,rfl⟩
    obtain ⟨j,rfl|rfl⟩ := Physical.supported_menu hm
    · have h : i = j := by simpa [Physical.promoted] using ha
      exact .inl (congrArg Physical.promoted h.symm)
    · have h : i = j := by simpa [Physical.competitive] using ha
      exact .inr (congrArg Physical.competitive h.symm)
  · rintro ⟨(rfl|rfl),hs⟩ <;> rcases a with t|t
    · simpa [Physical.promoted] using ha
    · fin_cases t <;> norm_num [Physical.classOf] at hs
    · simpa [Physical.competitive] using ha
    · fin_cases t <;> norm_num [Physical.classOf] at hs

theorem purchase_iff (h : Samples p X P) (k : ℕ) (i : Fin 3) :
    ∀ᵐ x ∂P, X.arm k x = .inl i ↔ x ∈ stateEvent X k i ∧ X.choice k x = 0 := by
  unfold Samples at h
  filter_upwards [h.positiveMenus, h.supportedArm] with x hm ha
  exact product_iff (p := p) i (hm k) (ha k)

theorem first_purchase (h : Samples p X P) (i : Fin 3) :
    P.real (stateEvent X 0 i ∩ {x | X.choice 0 x = 0}) = brandProbability p i := by
  rw [← first_probability h]
  exact congrArg ENNReal.toReal (measure_congr ((purchase_iff h 0 i).mono fun _ e => e.symm))

end CQL.Prominence.PolicyLaw
