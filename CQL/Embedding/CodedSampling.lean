module

public import CQL.Embedding.Observations
public import CQL.Embedding.FiniteLaw

/-!
# Reconstructing the full deterministic sampling process

A conditional arm law suffices because every arm fixes its own physical
menu, class and reward. The proof checks all four information stages and
the independence of the full menu sequence.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CQL.Embedding.Objective
open Probability

variable {S Ω : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

private theorem coded_explained (Y : ℕ → Ω → Arms T) (x : Ω) : Explained T (coded T Y) x :=
  fun _ => ⟨rfl,rfl,rfl⟩

variable [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace (Arms T)] [MeasurableSingletonClass (Arms T)]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → Arms T} {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

private theorem coded_joint_point (h : IncidenceLaw T β κ v₀ Y P) (t : ℕ)
    (ψ : PhysicalMenu (Arms T)) (s : S) {H : Set Ω}
    (hH : MeasurableSet[beforeMenu (coded T Y) t] H) :
    let X := coded T Y
    P ((H ∩ X.menu t ⁻¹' {ψ}) ∩ X.choice t ⁻¹' {s}) =
      ∫⁻ x in H, physicalMenuLaw (canonical T) {ψ} *
        classLaw β (pathValue X κ v₀ t x) (ψ.val.image (label T)) {s} ∂P := by
  let X := coded T Y
  dsimp only
  simp only [physicalMenuLaw_singleton, classLaw_singleton]
  by_cases hp : ∃ ω : Menu T.support, ψ = row T ω
  · obtain ⟨ω,rfl⟩ := hp
    rw [row_image, show (canonical T).mass (row T ω) = T.parameters.mass ω from mass_row T ω]
    by_cases hs : s ∈ ω.val
    · let i : Arms T := ⟨ω,⟨s,hs⟩⟩
      have he : (H ∩ X.menu t ⁻¹' {row T ω}) ∩ X.choice t ⁻¹' {s} = H ∩ Y t ⁻¹' {i} := by
        ext x
        exact and_assoc.trans (and_congr_right fun _ =>
          (arm_iff T i X (coded_explained T Y x) t).symm)
      rw [he, h.2 t i H (codedInfo_le T Y t _ hH)]
      simp only [ENNReal.ofReal_mul (T.parameters.mass_pos _).le]
      rfl
    · have he : (H ∩ X.menu t ⁻¹' {row T ω}) ∩ X.choice t ⁻¹' {s} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have hm : (Y t x).1 = ω := row_injective T hx.1.2
        have hc : (Y t x).2.val = s := hx.2
        apply hs
        rw [← hm, ← hc]
        exact (Y t x).2.property
      rw [he]
      simp [hs]
  · have hm : (canonical T).mass ψ = 0 := le_antisymm
      (not_lt.mp (mt (mass_pos T ψ).mp hp)) ((canonical T).mass_nonneg _)
    have he : X.menu t ⁻¹' {ψ} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hp ⟨(Y t x).1, (show X.menu t x = ψ from hx).symm⟩
    rw [he]
    simp [hm]

omit [MeasurableSingletonClass (Arms T)] mΩ in
private theorem class_measurable (Y : ℕ → Ω → Arms T) (κ : Prior S) (v₀ : Valuation S)
    (t : ℕ) (β : Sensitivity) (ψ : PhysicalMenu (Arms T)) (B : Set S) :
    Measurable[beforeMenu (coded T Y) t] fun x =>
      classLaw β (pathValue (coded T Y) κ v₀ t x) (ψ.val.image (label T)) B := by
  unfold classLaw
  simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun s _ =>
    (((measurable_logit β _ s).comp (path_measurable T (coded T Y) κ v₀ t)).ennreal_ofReal).mul
      measurable_const

omit [MeasurableSingletonClass S] in
private theorem coded_history_le (h : IncidenceLaw T β κ v₀ Y P) (t : ℕ) :
    beforeMenu (coded T Y) t ≤ mΩ :=
  (codedInfo_le T Y t).trans (measurable_past h.1 t).comap_le

private theorem coded_joint (h : IncidenceLaw T β κ v₀ Y P) (t : ℕ)
    (ψ : PhysicalMenu (Arms T)) (B : Set S) (hB : MeasurableSet B)
    (H : Set Ω) (hH : MeasurableSet[beforeMenu (coded T Y) t] H) :
    let X := coded T Y
    P ((H ∩ X.menu t ⁻¹' {ψ}) ∩ X.choice t ⁻¹' B) =
      ∫⁻ x in H, physicalMenuLaw (canonical T) {ψ} *
        classLaw β (pathValue X κ v₀ t x) (ψ.val.image (label T)) B ∂P := by
  let X := coded T Y
  let L := fun x => physicalMenuLaw (canonical T) {ψ} •
      classLaw β (pathValue X κ v₀ t x) (ψ.val.image (label T))
  have hh := finite_event (P := P) (J := H) (Y := X.choice t) (H := H ∩ X.menu t ⁻¹' {ψ}) (L := L)
    ((Measurable.of_discrete (f := label T)).comp (h.1 t))
    (fun s => by
      simp only [L, smul_apply, smul_eq_mul]
      exact measurable_const.mul
        ((class_measurable T Y κ v₀ t β ψ {s}).mono (coded_history_le T h t) le_rfl))
    (fun s => by
      simp only [L, smul_apply, smul_eq_mul]
      exact coded_joint_point T h t ψ s hH) B hB
  simp only [L, smul_apply, smul_eq_mul] at hh
  exact hh

private theorem coded_menu (h : IncidenceLaw T β κ v₀ Y P) (t : ℕ) :
    HasStepLaw P (beforeMenu (coded T Y) t) ((coded T Y).menu t)
      (fun _ => physicalMenuLaw (canonical T)) := by
  intro B hB
  refine ⟨measurable_const,fun H hH => finite_event
    (P := P) (J := H) (Y := (coded T Y).menu t) (H := H) (L := fun _ => physicalMenuLaw (canonical T))
    ((Measurable.of_discrete (f := fun i : Arms T => row T i.1)).comp (h.1 t))
    (fun _ => measurable_const) (fun ψ => ?_) B hB⟩
  have he (v : Valuation S) : classLaw β v (ψ.val.image (label T)) univ = 1 := by
    simp only [classLaw, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => logit_nonneg β v _ s),
      sum_logit_univ β v (ψ.property.image (label T)), ENNReal.ofReal_one]
  simpa only [preimage_univ,inter_univ,he,mul_one] using
    coded_joint T h t ψ univ MeasurableSet.univ H hH

private theorem coded_class (h : IncidenceLaw T β κ v₀ Y P) (t : ℕ) :
    let X := coded T Y
    HasStepLaw P (afterMenu X t) (X.choice t)
      (fun x => classLaw β (valueAtHistory κ v₀ (past (observed (canonical T) X) t x))
        ((X.menu t x).val.image (canonical T).classOf)) := by
  intro X
  have hm : Measurable (X.menu t) :=
    (Measurable.of_discrete (f := fun i : Arms T => row T i.1)).comp (h.1 t)
  have hc := HasStepLaw.givenFinite (P := P) (F := beforeMenu X t)
    (J := X.menu t) (Z := X.choice t) (W := fun _ => physicalMenuLaw (canonical T))
    (K := fun ψ x => classLaw β (pathValue X κ v₀ t x) (ψ.val.image (label T)))
    (coded_history_le T h t) hm (coded_menu T h t)
    (fun ψ B _ => class_measurable T Y κ v₀ t β ψ B) (coded_joint T h t)
  simp only [valueAtHistory_past]
  exact hc

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSingletonClass (Arms T)] mΩ in
private theorem one_law (i : Arms T) :
    representativeLaw (canonical T) (row T i.1) (label T i) = Measure.dirac i := by
  have hu : representatives (canonical T).classOf (row T i.1) (label T i) = {i} :=
    one_representative T i.1 i.2.val i.2.property
  have hw := (canonical T).implementation.sum_one (row T i.1) (label T i)
    (by change i.2.val ∈ (row T i.1).val.image (label T); rw [row_image]; exact i.2.property)
  rw [hu, Finset.sum_singleton] at hw
  rw [representativeLaw, hu, Finset.sum_singleton, hw, ENNReal.ofReal_one, one_smul]

private theorem determined {Ω' A : Type*} [MeasurableSpace A] {F : MeasurableSpace Ω'}
    [MeasurableSpace Ω'] {P : Measure Ω'} {Z : Ω' → A} {L : Ω' → Measure A}
    (hz : Measurable Z)
    (hm : ∀ B, Measurable[F] fun x => L x B) (he : ∀ x, L x = Measure.dirac (Z x)) :
    HasStepLaw P F Z L := by
  intro B hB
  refine ⟨hm _,fun H _ => ?_⟩
  have h (x : Ω') : L x B = (Z ⁻¹' B).indicator (fun _ => 1) x := by
    rw [he, Measure.dirac_apply' _ hB]
    rfl
  simp_rw [h]
  rw [lintegral_indicator (hz hB), setLIntegral_one, Measure.restrict_apply (hz hB), inter_comm]

omit [MeasurableSingletonClass S] [Fintype S] [DecidableEq S] mΩ in
private theorem known_pair {A : Type*} [DecidableEq A] [MeasurableSpace A]
    (X : Draws Ω A S) (t : ℕ) :
    Measurable[afterClass X t] (fun x => (X.menu t x, X.choice t x)) := by
  let : MeasurableSpace Ω := afterClass X t
  have hmenu : Measurable (X.menu t) :=
    (menuKnown X t).mono (show afterMenu X t ≤ afterClass X t from le_sup_left) le_rfl
  exact hmenu.prodMk (classKnown X t)

omit mΩ [DecidableEq S] in
private theorem known_law {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    (X : Draws Ω A S) (t : ℕ) (f : PhysicalMenu A → S → ℝ≥0∞) :
    Measurable[afterClass X t] (fun x => f (X.menu t x) (X.choice t x)) := by
  let : MeasurableSpace Ω := afterClass X t
  have hf : Measurable (fun q : PhysicalMenu A × S => f q.1 q.2) := Measurable.of_discrete
  exact hf.comp (known_pair X t)

private theorem implementation {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    (D : ObjectiveModel A S) (X : Draws Ω A S) (t : ℕ) (hm : Measurable (X.arm t))
    (hw : ∀ x, representativeLaw D (X.menu t x) (X.choice t x) = Measure.dirac (X.arm t x)) :
    HasStepLaw P (afterClass X t) (X.arm t)
      (fun x => representativeLaw D (X.menu t x) (X.choice t x)) :=
  determined (P := P) (F := afterClass X t) (Z := X.arm t)
    (L := fun x => representativeLaw D (X.menu t x) (X.choice t x))
    hm (fun B => known_law X t (fun ψ s => representativeLaw D ψ s B)) hw

omit [MeasurableSingletonClass (Arms T)] in
private theorem coded_implement (h : IncidenceLaw T β κ v₀ Y P) (t : ℕ) :
    let X := coded T Y
    HasStepLaw P (afterClass X t) (X.arm t)
      (fun x => representativeLaw (canonical T) (X.menu t x) (X.choice t x)) :=
  implementation (canonical T) (coded T Y) t (P := P) (h.1 t) (fun x => one_law T (Y t x))

/-- Every stage is sampled from the specified law, relative to its own
actual history. The potential processes are constant by construction. -/
theorem sampling_of_incidence [IsProbabilityMeasure P] (h : IncidenceLaw T β κ v₀ Y P) :
    ObjectiveSampling (canonical T) (rewards T) (coded T Y) P β κ v₀ := by
  let X := coded T Y
  refine ⟨inferInstance,inferInstance,
    fun t => (Measurable.of_discrete (f := fun i : Arms T => row T i.1)).comp (h.1 t),
    fun t => (Measurable.of_discrete (f := label T)).comp (h.1 t), h.1,
    fun _ _ => measurable_const, fun _ _ => hasLaw_dirac_of_ae_eq (.of_forall fun _ => rfl),
    independent_constants (P := P) (fun i : ℕ × Arms T => T.parameters.payoff i.2), ?_,
    indepFun_const_right (μ := P) (fun x k => X.menu k x)
      (fun j : ℕ × Arms T => T.parameters.payoff j.2), coded_menu T h, coded_class T h, coded_implement T h, ?_⟩
  · apply iid_of_step (L := physicalMenuLaw (canonical T))
    intro t
    apply (coded_menu T h t).of_le _ (fun _ _ => measurable_const)
    let : MeasurableSpace Ω := beforeMenu X t
    have hm : Measurable (past X.menu t) :=
      measurable_pi_iff.mpr fun i => (historyInfo_eval (physical X) i.isLt).fst
    exact hm.comap_le
  · intro t i
    change Indep (information (fun _ : Ω => T.parameters.payoff i)) _ P
    rw [information, MeasurableSpace.comap_const]
    exact indep_bot_left _

end CQL.Embedding.Objective
