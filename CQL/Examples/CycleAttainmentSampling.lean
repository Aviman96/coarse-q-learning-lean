module

public import CQL.Examples.CycleAttainmentPath

/-!
# Realization of the physical sampling assumptions

December 24, lines 149–205 and 1917–1932. A product of uniforms
realizes the menu process independently of all potential rewards.
The class and implementation draws have the prescribed conditional laws
at the actual information sets. Reward laws may be arbitrary.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function unitInterval

namespace CQL.Cycling.Robust.Attainment.Sampling
open Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S]
  {D : ObjectiveModel A S} {R : RewardLaws A} {β : Sensitivity}
  (r : Responses D R β) (κ : Prior S) (v₀ : Valuation S)

namespace Responses

private theorem separate :
    IndepFun (fun x k => (r.draws κ v₀).menu k x)
      (fun x (j : ℕ × A) => (r.draws κ v₀).potential j.1 j.2 x) (law A) := by
  let m (k : ℕ) : Index A := (k,.inl 0)
  let p (j : ℕ × A) : Index A := (j.1,.inr j.2)
  have hd : Disjoint (range m) (range p) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨k,rfl⟩ ⟨j,h⟩
    exact Sum.inr_ne_inl (congrArg Prod.snd h)
  have hi := independent.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  let menus (x : range m → I) (k : ℕ) := r.menu (x ⟨m k,mem_range_self _⟩)
  let pay (x : range p → I) (j : ℕ × A) := r.potential j.2 (x ⟨p j,mem_range_self _⟩)
  have hm : Measurable menus :=
    measurable_pi_iff.mpr fun k => r.menu_meas.comp (measurable_pi_apply _)
  have hp : Measurable pay :=
    measurable_pi_iff.mpr fun j => (r.potential_meas j.2).comp (measurable_pi_apply _)
  exact hi.comp hm hp

variable [MeasurableSingletonClass A] [MeasurableSingletonClass S]

private theorem menu_step (k : ℕ) :
    HasStepLaw (law A) (beforeMenu (r.draws κ v₀) k) ((r.draws κ v₀).menu k)
      (fun _ => physicalMenuLaw D) := by
  have h := (r.timing κ v₀ k).1
  exact response (P := law A) (F := beforeMenu (r.draws κ v₀) k)
    (u := fun x : Space A => x (k,.inl 0)) (z := fun _ => ())
    (f := fun _ => r.menu) (L := fun _ => physicalMenuLaw D)
    (h.trans (priorInfo_le _)) (measurable_pi_apply _)
    (Measure.infinitePi_map_eval (fun _ : Index A => (volume : Measure I)) (k,.inl 0))
    (indep_of_indep_of_le_left (fresh (k,.inl 0)) h) measurable_const (r.menu_meas.comp measurable_snd)
    (fun _ => r.menu_map)

private theorem choice_step (k : ℕ) :
    let X := r.draws κ v₀
    HasStepLaw (law A) (afterMenu X k) (X.choice k)
      (fun x => classLaw β (valueAtHistory κ v₀ (past (observed D X) k x))
        ((X.menu k x).val.image D.classOf)) := by
  dsimp only
  rw [r.choice_eq κ v₀ k]
  have h := (r.timing κ v₀ k).2.1
  exact response (P := law A) (F := afterMenu (r.draws κ v₀) k)
    (u := fun x : Space A => x (k,.inl 1)) (f := r.choice) (z := r.input κ v₀ k)
    (L := fun z : Valuation S × PhysicalMenu A => classLaw β z.1 (z.2.val.image D.classOf))
    (h.trans (priorInfo_le _)) (measurable_pi_apply _)
    (Measure.infinitePi_map_eval (fun _ : Index A => (volume : Measure I)) (k,.inl 1))
    (indep_of_indep_of_le_left (fresh (k,.inl 1)) h) (r.input_meas κ v₀ k) r.choice_meas r.choice_map

private theorem arm_step (k : ℕ) :
    let X := r.draws κ v₀
    HasStepLaw (law A) (afterClass X k) (X.arm k)
      (fun x => representativeLaw D (X.menu k x) (X.choice k x)) := by
  let X := r.draws κ v₀
  let z (x : Space A) := (X.menu k x,X.choice k x)
  have hz : Measurable[afterClass X k] z :=
    ((menuKnown X k).mono le_sup_left le_rfl).prodMk (classKnown X k)
  have h := (r.timing κ v₀ k).2.2.1
  have he : (fun x => volume.map (r.arm (z x))) =
      fun x => representativeLaw D (X.menu k x) (X.choice k x) :=
    funext fun x => r.arm_map (z x) (r.available κ v₀ k x)
  dsimp only
  rw [← he]
  exact response (P := law A) (F := afterClass X k) (f := r.arm) (z := z)
    (u := fun x : Space A => x (k,.inl 2)) (L := fun t => volume.map (r.arm t))
    (h.trans (priorInfo_le _)) (measurable_pi_apply _)
    (Measure.infinitePi_map_eval (fun _ : Index A => (volume : Measure I)) (k,.inl 2))
    (indep_of_indep_of_le_left (fresh (k,.inl 2)) h) hz r.arm_meas (fun _ => rfl)

theorem sampling : ObjectiveSampling D R (r.draws κ v₀) (law A) β κ v₀ := by
  let X := r.draws κ v₀
  have hm (k : ℕ) : Measurable (physical X k) :=
    (r.timing κ v₀ k).2.2.2.2.mono (priorInfo_le _) le_rfl
  have hp (k : ℕ) (a : A) : Measurable (X.potential k a) :=
    (r.potential_meas a).comp (measurable_pi_apply ((k,.inr a) : Index A))
  refine ⟨inferInstance,inferInstance,fun k => (hm k).fst,fun k => (hm k).snd.fst,
    fun k => (hm k).snd.snd.fst,hp,?_,?_,?_,r.separate κ v₀,
    r.menu_step κ v₀,r.choice_step κ v₀,r.arm_step κ v₀,?_⟩
  · intro k a
    refine ⟨(hp k a).aemeasurable,?_⟩
    change (law A).map (r.potential a ∘ (fun x : Space A => x (k,.inr a))) = _
    rw [← Measure.map_map (r.potential_meas a)
      (measurable_pi_apply (X := fun _ : Index A => I) (k,.inr a)),
      law,Measure.infinitePi_map_eval,r.potential_map]
  · let p (j : ℕ × A) : Index A := (j.1,.inr j.2)
    have h : Injective p := by
      intro i j he
      simpa [p,Prod.ext_iff] using he
    exact (independent.precomp h).comp (fun j => r.potential j.2) (fun j => r.potential_meas _)
  · let m (k : ℕ) : Index A := (k,.inl 0)
    have h : Injective m := fun _ _ he => congrArg Prod.fst he
    exact (independent.precomp h).comp (fun _ => r.menu) (fun _ => r.menu_meas)
  · intro k a
    have h : information (X.potential k a) ≤ information (fun x : Space A => x (k,.inr a)) :=
      ((r.potential_meas a).comp (comap_measurable _)).comap_le
    exact indep_of_indep_of_le (fresh (k,.inr a)).symm h (r.timing κ v₀ k).2.2.2.1

end Responses

/-- Existence on a fixed probability space for each specification of the
model, reward laws, finite sensitivity and prior. No boundedness of the
reward realizations is imposed. -/
theorem exists_sampling [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [Nonempty A] [Nonempty S] (D : ObjectiveModel A S) (R : RewardLaws A)
    (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) :
    ∃ X : Draws (Space A) A S, ObjectiveSampling D R X (law A) β κ v₀ := by
  obtain ⟨r⟩ := responses D R β
  exact ⟨_,r.sampling κ v₀⟩

end CQL.Cycling.Robust.Attainment.Sampling
