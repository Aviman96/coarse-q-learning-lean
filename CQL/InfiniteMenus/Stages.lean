module

public import CQL.InfiniteMenus.Conditional
public import CQL.InfiniteMenus.Transition
public import CQL.MenuRewards.History

/-!
# From fresh physical draws to adaptive histories

The pre-period information may be richer than the observed history.
The state must be fresh. Given that state the class logits depend only
on the observed menu and the past valuation.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.InfiniteMenus.Data
open Probability

variable {Z A S : Type*} [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S]
  [Fintype S] [MeasurableSpace S] (D : Data Z A S)
  {Ω : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {m : Ω → Z} {v : Ω → Valuation S}

private theorem remove_state (β : Sensitivity) (hF : F ≤ mΩ)
    (hv : Measurable[F] v) (hm : Measurable m)
    (state : HasStepLaw P F m (fun _ => D.state)) {Y : Ω → Observation S}
    (hY : HasStepLaw P (F ⊔ information m) Y (fun x =>
      ∑ s : S, ENNReal.ofReal (logit β (v x) (D.menu (m x)).val s) •
        (D.row s (m x)).map (tag (D.menu (m x)) s))) :
    HasStepLaw P F Y (fun x => D.experiment β (v x)) := by
  intro B hB
  refine ⟨(Measure.measurable_coe hB).comp ((D.measurable_experiment β).comp hv),?_⟩
  intro H hH
  rw [(hY B hB).2 H (le_sup_left (α := MeasurableSpace Ω) H hH)]
  simp only [sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (measurable_tag _ _) hB,
    D.split_cell,D.experiment_apply _ _ hB]
  have hf (p : PhysicalMenu S) (s : S) :
      Measurable[F] fun x => ENNReal.ofReal (logit β (v x) p.val s) :=
    ((measurable_logit β _ _).comp hv).ennreal_ofReal
  have hl (p : PhysicalMenu S) (s : S) :
      Measurable fun x => ENNReal.ofReal (logit β (v x) p.val s) * D.piece p s B (m x) :=
    ((hf p s).mono hF le_rfl).mul ((D.measurable_piece p s hB).comp hm)
  have hr (p : PhysicalMenu S) (s : S) :
      Measurable fun x => ENNReal.ofReal (logit β (v x) p.val s) *
        ∫⁻ z, D.piece p s B z ∂D.state :=
    ((hf p s).mono hF le_rfl).mul measurable_const
  rw [lintegral_finsetSum _ (fun p _ => Finset.measurable_fun_sum _ fun s _ => hl p s),
    lintegral_finsetSum _ (fun p _ => Finset.measurable_fun_sum _ fun s _ => hr p s)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lintegral_finsetSum _ (fun s _ => hl p s),lintegral_finsetSum _ (fun s _ => hr p s)]
  exact Finset.sum_congr rfl fun s _ =>
    weighted hF hm state hH (hf p s) (D.measurable_piece p s hB)

private theorem tagged_measurable (s : S) (B : Set (Observation S)) (hB : MeasurableSet B) :
    Measurable fun z => (D.row s z).map (tag (D.menu z) s) B := by
  have he : (fun z => (D.row s z).map (tag (D.menu z) s) B) =
      fun z => ∑ p, D.piece p s B z := by
    funext z
    rw [Measure.map_apply (measurable_tag _ _) hB,Finset.sum_eq_single (D.menu z)]
    · simp [piece,cell]
    · intro p _ hp
      simp [piece,cell,hp.symm]
    · simp
  rw [he]
  exact Finset.measurable_fun_sum _ fun p _ => D.measurable_piece p s hB

variable [MeasurableSingletonClass S]

/-- Draw the state, choose a class, implement a representative, and
draw its reward. None of the four assumptions concerns the reduced law. -/
theorem staged_step (β : Sensitivity) (hF : F ≤ mΩ)
    (hv : Measurable[F] v) {c : Ω → S} {a : Ω → A} {r : Ω → ℝ}
    (hm : Measurable m) (hc : Measurable c) (ha : Measurable a)
    (state : HasStepLaw P F m (fun _ => D.state))
    (choice : HasStepLaw P (F ⊔ information m) c
      (fun x => classLaw β (v x) (D.menu (m x)).val))
    (arm : HasStepLaw P (F ⊔ information m ⊔ information c) a
      (fun x => D.implement (c x) (m x)))
    (reward : HasStepLaw P (F ⊔ information m ⊔ information c ⊔ information a) r
      (fun x => D.reward (a x))) :
    HasStepLaw P F (fun x => ((D.menu (m x)).val,c x,r x)) (fun x => D.experiment β (v x)) := by
  let G := F ⊔ information m
  let H := G ⊔ information c
  let _ : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := sup_le hF hm.comap_le
  have hH : H ≤ mΩ := sup_le hG hc.comap_le
  have gm : Measurable[G] m := (comap_measurable m).mono le_sup_right le_rfl
  have hm' : Measurable[H] m := gm.mono le_sup_left le_rfl
  have hc' : Measurable[H] c := (comap_measurable c).mono le_sup_right le_rfl
  have hr : HasStepLaw P H r (fun x => D.row (c x) (m x)) :=
    compose_step (K := D.reward) hH ha arm reward
  let U (s : S) (z : Z) := (D.row s z).map (tag (D.menu z) s)
  have hU (s : S) (B : Set (Observation S)) (hB : MeasurableSet B) :
      Measurable[G] fun x => U s (m x) B :=
    (D.tagged_measurable s B hB).comp gm
  have hR : HasStepLaw P H (fun x => ((D.menu (m x)).val,c x,r x))
      (fun x => U (c x) (m x)) :=
    HasStepLaw.selectFinite (J := fun x => (D.menu (m x),c x)) hH
      ((D.measurable.comp hm').prodMk hc')
      (K := fun j x => (D.row (c x) (m x)).map (tag j.1 j.2))
      (Z := fun j => tag j.1 j.2 ∘ r)
      (fun j => hr.map (measurable_tag j.1 j.2))
  have hC := HasStepLaw.eliminateFinite hG hc choice (K := fun s x => U s (m x)) hU hR
  simp only [classLaw_singleton] at hC
  exact D.remove_state β hF hv hm state hC

end CQL.InfiniteMenus.Data
