module

public import CQL.Probability.MartingaleSums
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Maximal control of chronological martingale sums

Appendix A.10, December 24 manuscript, physical p. 58, lines 2529–2539.
Keeping the sum of squares inside the maximal inequality preserves the
dimension-independent variance bound for the two blocks of (A.11).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace CQL.Probability

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℕ mΩ}

private theorem infinite_maximal {f : ℕ → Ω → ℝ} (hf : Submartingale f F P)
    (hn : 0 ≤ f) {C : ℝ} (hb : ∀ n, (∫ x, f n x ∂P) ≤ C)
    {r : ℝ} (hr : 0 < r) :
    r * P.real {x | ∃ k, r < f k x} ≤ C := by
  let B (n : ℕ) := {x | ∃ k ≤ n, r < f k x}
  have hm : Monotone B := by
    rintro n l hnl x ⟨k, hk, hx⟩
    exact ⟨k, hk.trans hnl, hx⟩
  have hB : {x | ∃ k, r < f k x} = ⋃ n, B n := by
    ext x
    simp only [B, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨k,hk⟩ => ⟨k,k,le_rfl,hk⟩, fun ⟨_,k,_,hk⟩ => ⟨k,hk⟩⟩
  rw [hB, Measure.real_def]
  have hlim := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iUnion_atTop (μ := P) hm)
  apply le_of_tendsto (hlim.const_mul r)
  refine Eventually.of_forall fun n => ?_
  let a : ℝ≥0 := ⟨r, hr.le⟩
  have h : (a : ℝ≥0∞) * P (B n) ≤ ENNReal.ofReal (∫ x, f n x ∂P) := by
    refine le_trans ?_ ((maximal_ineq hf hn (ε := a) n).trans
      (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hf.integrable n)
        (Eventually.of_forall (hn n)))))
    apply mul_le_mul_right
    apply measure_mono
    rintro x ⟨k, hk, hx⟩
    apply (Finset.le_sup'_iff _ (f := fun i => f i x) (a := r)).mpr
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hx.le⟩
  have h' := (ENNReal.le_ofReal_iff_toReal_le
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (integral_nonneg (hn n))).mp h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
  exact h'.trans (hb n)

private theorem martingale_square {f : ℕ → Ω → ℝ} (hf : Martingale f F P)
    (h₂ : ∀ n, MemLp (f n) 2 P) :
    Submartingale (fun n x => f n x ^ 2) F P := by
  refine ⟨fun n => (hf.stronglyMeasurable n).pow 2, fun n l hnl => ?_,
    fun n => (h₂ n).integrable_sq⟩
  have hpos : 0 ≤ᵐ[P] Var[f l; P | F n] :=
    condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [hpos, condVar_ae_eq_condExp_sq_sub_sq_condExp (F.le n) (h₂ l),
    hf.condExp_ae_eq hnl] with x hx he he'
  rw [he, Pi.sub_apply, Pi.pow_apply, he'] at hx
  exact sub_nonneg.mp hx

variable [Fintype ι]

private theorem energy_submartingale {f : ι → ℕ → Ω → ℝ} (hf : ∀ i, Martingale (f i) F P)
    (h₂ : ∀ i n, MemLp (f i n) 2 P) :
    Submartingale (fun n x => ∑ i, f i n x ^ 2) F P := by
  classical
  suffices ∀ I : Finset ι, Submartingale (fun n x => ∑ i ∈ I, f i n x ^ 2) F P from
    this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (martingale_const F P (0 : ℝ)).submartingale
  | @insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (martingale_square (hf i) (h₂ i)).add ih

/-- A deterministic energy budget for all finite prefixes bounds the probability
of *any* strict crossing by the total squared norm of the partial sums. -/
theorem chronologicalSum_energy_maximal {d : ι → ℕ → Ω → ℝ}
    (hd : ∀ i k, Measurable[F (k+1)] (d i k)) (h₂ : ∀ i k, MemLp (d i k) 2 P)
    (hz : ∀ i k, P[d i k | F k] =ᵐ[P] 0) {C : ℝ}
    (hb : ∀ n, (∑ k ∈ Finset.range n, ∫ x, ∑ i, d i k x ^ 2 ∂P) ≤ C)
    {r : ℝ} (hr : 0 < r) :
    r * P.real {x | ∃ l, r < ∑ i, chronologicalSum (d i) l x ^ 2} ≤ C := by
  have hs := energy_submartingale
    (fun i => chronologicalSum_martingale (hd i) (h₂ i) (hz i))
    (fun i => chronologicalSum_memLp (h₂ i))
  refine infinite_maximal hs (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hr
  intro n
  rw [integral_finsetSum _ (fun i _ => (chronologicalSum_memLp (h₂ i) n).integrable_sq)]
  simp_rw [chronologicalSum_integral_sq (hd _) (h₂ _) (hz _)]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (hb n)
  exact Finset.sum_congr rfl fun k _ =>
    (integral_finsetSum _ (fun i _ => (h₂ i k).integrable_sq)).symm

/-- Conditional maximal inequality at any deterministic date. Testing on every
event known at date `n` retains its probability as a factor, even for arbitrarily
rare events. The norm is represented by its squared Euclidean energy. -/
theorem chronologicalSum_energy_tail {u : ι → ℕ → Ω → ℝ}
    (hu : ∀ i k, Measurable[F (k+1)] (u i k) ∧ MemLp (u i k) 2 P ∧
      (P[u i k | F k] =ᵐ[P] 0)) {C : ℝ}
    (hb : ∀ k, ∀ᵐ x ∂P, P[fun y => ∑ i, u i k y ^ 2 | F k] x ≤ C)
    {w : ℕ → ℝ} (hw : Summable (fun k => w k ^ 2)) (n : ℕ) {E : Set Ω}
    (hE : MeasurableSet[F n] E) {r : ℝ} (hr : 0 < r) :
    let p := fun i => chronologicalSum (fun k => w k • u i k)
    P.real (E ∩ {x | ∃ l ≥ n, r < ∑ i, (p i l x - p i n x) ^ 2}) ≤
      P.real E * (C / r * ∑' j, w (n+j) ^ 2) := by
  let G : Filtration ℕ mΩ := ⟨fun k => F (n+k),
    fun _ _ h => F.mono (Nat.add_le_add_left h n), fun k => F.le (n+k)⟩
  let d (i : ι) (k : ℕ) := E.indicator (w (n+k) • u i (n+k))
  have hEk (k : ℕ) : MeasurableSet[G k] E := F.mono (Nat.le_add_right n k) _ hE
  have hE' : MeasurableSet E := F.le n _ hE
  have hd (i : ι) (k : ℕ) : Measurable[G (k+1)] (d i k) :=
    ((hu i (n+k)).1.const_smul _).indicator (hEk (k+1))
  have h₂ (i : ι) (k : ℕ) : MemLp (d i k) 2 P :=
    ((hu i (n+k)).2.1.const_smul _).indicator hE'.nullMeasurableSet
  have hz (i : ι) (k : ℕ) : P[d i k | G k] =ᵐ[P] 0 := by
    refine (condExp_indicator (((hu i (n+k)).2.1.const_smul (w (n+k))).integrable one_le_two)
      (hEk k)).trans ?_
    filter_upwards [condExp_smul (μ := P) (w (n+k)) (u i (n+k)) (F (n+k)),
      (hu i (n+k)).2.2] with x hx hzero
    change E.indicator (P[w (n+k) • u i (n+k) | F (n+k)]) x = 0
    by_cases h : x ∈ E
    · simp [indicator_of_mem h, hx, hzero]
    · exact indicator_of_notMem h _
  let energy (k : ℕ) (x : Ω) := ∑ i, u i (n+k) x ^ 2
  have hstep (k : ℕ) : (∫ x in E, energy k x ∂P) ≤ P.real E * C := by
    have hi : Integrable (energy k) P :=
      integrable_finsetSum _ fun i _ => (hu i (n+k)).2.1.integrable_sq
    rw [← setIntegral_condExp (G.le k) hi (hEk k)]
    exact (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const C).integrableOn (hb (n+k))).trans_eq (setIntegral_const C)
  have hCE : 0 ≤ P.real E * C :=
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hstep 0)
  have hshift : Summable (fun k => w (n+k) ^ 2) :=
    hw.comp_injective (i := fun k => n+k) fun _ _ h => Nat.add_left_cancel h
  have hbudget (l : ℕ) : (∑ k ∈ Finset.range l, ∫ x, ∑ i, d i k x ^ 2 ∂P) ≤
      (P.real E * C) * ∑' j, w (n+j) ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hshift.sum_le_tsum (Finset.range l) fun _ _ => sq_nonneg _) hCE)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have he (x : Ω) : (∑ i, d i k x ^ 2) = w (n+k) ^ 2 * E.indicator (energy k) x := by
      by_cases hx : x ∈ E
      · simp only [d, indicator_of_mem hx, Pi.smul_apply, smul_eq_mul, mul_pow, energy,
          Finset.mul_sum]
      · simp [d, hx]
    simp_rw [he]
    rw [integral_const_mul, integral_indicator hE', mul_comm (P.real E * C)]
    exact mul_le_mul_of_nonneg_left (hstep k) (sq_nonneg _)
  dsimp only
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀' hr, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hr.le)
    (chronologicalSum_energy_maximal hd h₂ hz hbudget hr)
  rintro x ⟨hx,l,hl,hcross⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨j, ?_⟩
  simpa only [chronologicalSum, Finset.sum_range_add, add_sub_cancel_left, d,
    indicator_of_mem hx] using hcross

/-- The eventwise formulation and the usual conditional probability bound agree.
Trimming restricts the test events exactly to the given information. -/
theorem condExp_indicator_le_iff_inter {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {B : Set Ω} (hB : MeasurableSet[mΩ] B) {c : ℝ} :
    (P[B.indicator (fun _ => (1 : ℝ)) | H] ≤ᵐ[P] fun _ => c) ↔
      ∀ E : Set Ω, MeasurableSet[H] E → P.real (E ∩ B) ≤ P.real E * c := by
  let Z := B.indicator (fun _ => (1 : ℝ))
  have hi : Integrable Z P := (integrable_const _).indicator hB
  have he (E : Set Ω) (hE : MeasurableSet[H] E) :
      (∫ x in E, P[Z | H] x ∂P) = P.real (E ∩ B) := by
    rw [setIntegral_condExp hH hi hE]
    unfold Z
    rw [setIntegral_indicator hB,
      setIntegral_const, smul_eq_mul, mul_one]
  constructor
  · intro h E hE
    rw [← he E hE]
    exact (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const c).integrableOn h).trans_eq (setIntegral_const c)
  · intro h
    apply ae_le_of_ae_le_trim (hm := hH)
    refine ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim hH stronglyMeasurable_condExp) (integrable_const c) ?_
    intro E hE _
    rw [← setIntegral_trim hH stronglyMeasurable_condExp hE,
      ← setIntegral_trim hH stronglyMeasurable_const hE, he E hE, setIntegral_const]
    exact h E hE

end CQL.Probability
