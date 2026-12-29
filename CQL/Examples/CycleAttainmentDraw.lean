module

public import CQL.Probability.ObjectiveTransition
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Representation

/-!
# Independent randomization for the physical example

The information just before a draw can contain any measurable function
of earlier randomizations. Conditional on it, a measurable response to a
fresh coordinate has its prescribed law. The proof uses the defining
set integrals of the physical sampling interface.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function unitInterval

namespace CQL.Cycling.Robust.Attainment.Sampling
open Probability

/-- At each date use separate uniforms for menu, class, implementation
and every potential reward. -/
abbrev Index (A : Type*) := ℕ × (Fin 3 ⊕ A)

abbrev Space (A : Type*) := Index A → I

variable {A : Type*}

abbrev law (A : Type*) : Measure (Space A) :=
  Measure.infinitePi (fun _ : Index A => (volume : Measure I))

def stage (i : Index A) : ℕ :=
  4 * i.1 + Sum.elim Fin.val (fun _ => 3) i.2

abbrev priorInfo (A : Type*) (n : ℕ) : MeasurableSpace (Space A) :=
  ⨆ i : Index A, ⨆ (_ : stage i < n), information (fun x : Space A => x i)

theorem priorInfo_mono : Monotone (priorInfo A) := by
  intro m n h
  exact iSup_mono fun i => iSup_mono' fun hi => ⟨lt_of_lt_of_le hi h,le_rfl⟩

theorem priorInfo_le (n : ℕ) : priorInfo A n ≤ (inferInstance : MeasurableSpace (Space A)) :=
  iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le

theorem earlier {i : Index A} {n : ℕ} (hi : stage i < n) :
    Measurable[priorInfo A n] (fun x : Space A => x i) :=
  (comap_measurable _).mono (le_iSup₂_of_le i hi le_rfl) le_rfl

theorem independent :
    iIndepFun (fun (i : Index A) (x : Space A) => x i) (law A) :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

theorem fresh (i : Index A) :
    Indep (priorInfo A (stage i)) (information (fun x : Space A => x i)) (law A) := by
  have hd : Disjoint {j : Index A | stage j < stage i} {i} := by simp
  have h := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le)
    independent.iIndep hd
  exact indep_of_indep_of_le_right h (le_iSup₂_of_le i (mem_singleton i) le_rfl)

section Response

variable {Ω E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → I} {z : Ω → E}
    {f : E → I → Y} {L : E → Measure Y}

/-- Restricting to any event known before the draw preserves the
product of the restricted state law with the fresh uniform law. -/
private theorem restricted_product (hF : F ≤ mΩ)
    (hu : Measurable u) (hl : P.map u = volume) (hi : Indep F (information u) P)
    (hz : Measurable[F] z) {H : Set Ω} (hH : MeasurableSet[F] H) :
    (P.restrict H).map (fun x => (z x,u x)) = ((P.restrict H).map z).prod volume := by
  have he := hz.mono hF le_rfl
  symm
  apply Measure.prod_eq
  intro B U hB hU
  rw [Measure.map_apply (he.prodMk hu) (hB.prod hU),Measure.map_apply he hB,
    Measure.restrict_apply' (hF _ hH),Measure.restrict_apply' (hF _ hH)]
  have hs : (fun x => (z x,u x)) ⁻¹' (B ×ˢ U) ∩ H =
      (z ⁻¹' B ∩ H) ∩ u ⁻¹' U := by
    ext x
    exact and_right_comm
  rw [hs, (hi.indepSet_of_measurableSet ((hz hB).inter hH)
    ((comap_measurable _) hU)).measure_inter_eq_mul,← Measure.map_apply hu hU,hl]

theorem response (hF : F ≤ mΩ)
    (hu : Measurable u) (hl : P.map u = volume) (hi : Indep F (information u) P)
    (hz : Measurable[F] z) (hf : Measurable (uncurry f)) (hL : ∀ a, volume.map (f a) = L a) :
    HasStepLaw P F (fun x => f (z x) (u x)) (fun x => L (z x)) := by
  intro B hB
  have hs := hf hB
  have he (a : E) : L a B = volume (Prod.mk a ⁻¹' (uncurry f ⁻¹' B)) := by
    rw [← hL,Measure.map_apply hf.of_uncurry_left hB]
    rfl
  have hsec : Measurable (fun a : E => L a B) := by
    simp_rw [he]
    exact measurable_measure_prodMk_left hs
  refine ⟨hsec.comp hz,fun H hH => ?_⟩
  have hpair := (hz.mono hF le_rfl).prodMk hu
  rw [inter_comm,← Measure.restrict_apply' (hF _ hH)]
  change (P.restrict H) ((fun x => (z x,u x)) ⁻¹' (uncurry f ⁻¹' B)) = _
  rw [← Measure.map_apply hpair hs,restricted_product hF hu hl hi hz hH,Measure.prod_apply hs,
    ← lintegral_map hsec (hz.mono hF le_rfl)]
  simp_rw [he]

end Response

end CQL.Cycling.Robust.Attainment.Sampling
