module

public import CQL.MenuScores.Bandit

/-! # A predictable implementation of the direct online policy -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
namespace CQL.MenuScores
open Probability Cycling.Robust.Attainment.Sampling

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def chooseFlagged (p : (I → Bool) × (I → Bool)) : I :=
  if h : ∃ i, p.1 i = true then h.choose
  else if g : ∃ i, p.2 i = true then g.choose else Classical.arbitrary _

def flags (k : ℕ) (m : Memory I) : (I → Bool) × (I → Bool) :=
  (fun i => if (m.2 i : ℝ) < Real.sqrt k then true else false,
   fun i => if ∀ j, m.1 j ≤ m.1 i then true else false)

def pick (k : ℕ) (m : Memory I) : I := chooseFlagged (flags k m)

omit [DecidableEq I] in
theorem pick_rule (k : ℕ) (m : Memory I) : ExploreOrMaximize k m (pick k m) := by
  by_cases h : ∃ i, (flags k m).1 i = true
  · left
    rw [pick,chooseFlagged,dite_eq_left h]
    simpa [flags] using h.choose_spec
  · right
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ m.1 Finset.univ_nonempty
    have g : ∃ i, (flags k m).2 i = true :=
      ⟨i,by simp [flags,show ∀ j, m.1 j ≤ m.1 i from fun j => hi j (Finset.mem_univ _)]⟩
    rw [pick,chooseFlagged,dite_eq_right h,dite_eq_left g]
    constructor
    · intro a
      exact le_of_not_gt fun ha => h ⟨a,by simp [flags,ha]⟩
    · simpa [flags] using g.choose_spec

variable [MeasurableSpace I] [MeasurableSingletonClass I]

omit [DecidableEq I] [MeasurableSingletonClass I] in
theorem measurable_pick (k : ℕ) : Measurable (pick k (I := I)) := by
  have ha (i : I) : Measurable (fun m : Memory I => m.1 i) :=
    (measurable_pi_apply _).comp measurable_fst
  have hb (i : I) : Measurable (fun m : Memory I => (m.2 i : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
      ((measurable_pi_apply _).comp measurable_snd)
  have he (i : I) : MeasurableSet {m : Memory I | ∀ j, m.1 j ≤ m.1 i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (ha j) (ha i)
  have hf : Measurable (flags k (I := I)) :=
    (measurable_pi_iff.mpr fun i => Measurable.ite (measurableSet_lt (hb i) measurable_const)
      measurable_const measurable_const).prodMk (measurable_pi_iff.mpr fun i =>
        Measurable.ite (he i) measurable_const measurable_const)
  exact (Measurable.of_discrete (f := chooseFlagged)).comp hf

omit [Fintype I] [Nonempty I] in
private theorem update_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] (κ : Prior I)
    {m : Ω → Memory I} {z : Ω → I} {r : Ω → ℝ}
    (hm : Measurable m) (hz : Measurable z) (hr : Measurable r) :
    Measurable (fun x => update κ (m x) (z x) (r x)) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) (measurable_pi_iff.mpr fun i => ?_)
  · have hv := (measurable_pi_apply i).comp hm.fst
    have hc := (measurable_pi_apply i).comp hm.snd
    exact Measurable.ite (hz (measurableSet_singleton i))
      (hv.add ((measurable_const.div ((measurable_const.add
        ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp hc)).add_const _)).mul
          (hr.sub hv))) hv
  · have hc := (measurable_pi_apply i).comp hm.snd
    exact Measurable.ite (hz (measurableSet_singleton i)) (hc.add_const _) hc

private def run (κ : Prior I) (v₀ : Valuation I) (g : I → unitInterval → ℝ) :
    ℕ → Space I → Memory I
  | 0, _ => (v₀,fun _ => 0)
  | k+1, x =>
    let m := run κ v₀ g k x
    let i := pick k m
    update κ m i (g i (x (k,.inl 0)))

/-- The selected plan precedes the fresh draw. An evaluation exists on a
fixed product space for every family of response distributions. -/
theorem evaluation_exists (R : RewardLaws I) (κ : Prior I) (v₀ : Valuation I) :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace (Space I)))
      (z : ℕ → Space I → I) (r : ℕ → Space I → ℝ), Evaluation F (law I) R κ v₀ z r := by
  let _ := R.probability
  choose g hg hl using fun i => (R.law i).exists_measurable_map_eq
  have mg : Measurable (uncurry g) := measurable_from_prod_countable_right hg
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Space I)) :=
    ⟨fun k => priorInfo I (4*k), fun _ _ h => priorInfo_mono (Nat.mul_le_mul_left _ h),
      fun _ => priorInfo_le _⟩
  let m := run κ v₀ g
  let z (k : ℕ) (x : Space I) := pick k (m k x)
  let r (k : ℕ) (x : Space I) := g (z k x) (x (k,.inl 0))
  have step (k : ℕ) : m (k+1) = fun x => update κ (m k x) (z k x) (r k x) := rfl
  have hr (k : ℕ) (hz : Measurable[F k] (z k)) : Measurable[F (k+1)] (r k) := by
    have hi : stage ((k,.inl 0) : Index I) < 4*(k+1) := by
      simp only [stage,Sum.elim_inl,Fin.val_zero]
      omega
    exact mg.comp ((hz.mono (F.mono (Nat.le_succ k)) le_rfl).prodMk (earlier hi))
  have hm (k : ℕ) : Measurable[F k] (m k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hz := (measurable_pick k).comp ih
      rw [step]
      exact update_measurable (mΩ := F (k+1)) κ (ih.mono (F.mono (Nat.le_succ k)) le_rfl)
        (hz.mono (F.mono (Nat.le_succ k)) le_rfl) (hr k hz)
  have hz (k : ℕ) : Measurable[F k] (z k) := (measurable_pick k).comp (hm k)
  refine ⟨F,z,r,hz,fun k => hr k (hz k),?_,?_⟩
  · intro x k
    have he (n : ℕ) : memory κ v₀ (fun j => z j x) (fun j => r j x) n = m n x := by
      induction n with
      | zero => exact Prod.ext rfl (funext fun i => visitsBefore_zero (fun j => z j x) i)
      | succ n ih => rw [memory_succ,ih,step]
    rw [he]
    exact pick_rule k (m k x)
  · intro k
    have hi : F k ≤ priorInfo I (stage ((k,.inl 0) : Index I)) := le_rfl
    exact response (P := law I) (F := F k) (u := fun x : Space I => x (k,.inl 0))
      (z := z k) (f := g) (L := R.law) (F.le k) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval (fun _ : Index I => (volume : Measure unitInterval)) (k,.inl 0))
      (ProbabilityTheory.indep_of_indep_of_le_left (fresh (k,.inl 0)) hi) (hz k) mg hl

end CQL.MenuScores
