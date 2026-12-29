module

public import CQL.Probability.ReducedTransition
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Equality in law of entire observed histories

Appendix A, lines 152–159 (physical PDF page 48). Conditional equality
gives equality on every finite prefix by induction. Each finite collection
of times lies in a prefix, so the finite-dimensional laws determine the
measure on the entire countable product.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace CQL.Probability

variable {E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']

private def appendObservation {k : ℕ} (u : (Fin k → E) × E) : Fin (k+1) → E :=
  Fin.lastCases u.2 u.1

private theorem measurable_appendObservation (k : ℕ) :
    Measurable (appendObservation (E := E) (k := k)) := by
  apply measurable_pi_iff.mpr
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [appendObservation] using
      (measurable_snd : Measurable (Prod.snd (α := Fin k → E) (β := E)))
  · simpa [appendObservation, Function.comp_def] using ((measurable_pi_apply (X := fun _ : Fin k => E) i).comp
      (measurable_fst (β := E)))

omit [MeasurableSpace E] [MeasurableSpace Ω] in
private theorem append_past (Y : ℕ → Ω → E) (k : ℕ) :
    past Y (k+1) = appendObservation ∘ (fun x => (past Y k x,Y k x)) := by
  funext x j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [appendObservation, past]

/-- Unique observations in law, allowing different underlying probability spaces. -/
theorem history_law_unique (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Y : ℕ → Ω → E) (Y' : ℕ → Ω' → E) (hY : ∀ k, Measurable (Y k)) (hY' : ∀ k, Measurable (Y' k))
    (K : (k : ℕ) → (Fin k → E) → Measure E) (hK : ∀ k, Measurable (K k))
    (h : ∀ k, HasStepLaw P (historyInfo Y k) (Y k) (fun x => K k (past Y k x)))
    (h' : ∀ k, HasStepLaw P' (historyInfo Y' k) (Y' k) (fun x => K k (past Y' k x))) :
    (∀ k, P.map (past Y k) = P'.map (past Y' k)) ∧
      P.map (fun x k => Y k x) = P'.map (fun x k => Y' k x) := by
  have hprefix (k : ℕ) : P.map (past Y k) = P'.map (past Y' k) := by
    induction k with
    | zero =>
      have h0 : past Y 0 = fun _ => (Fin.elim0 : Fin 0 → E) := Subsingleton.elim _ _
      have h0' : past Y' 0 = fun _ => (Fin.elim0 : Fin 0 → E) := Subsingleton.elim _ _
      simp [h0,h0',Measure.map_const]
    | succ k ih =>
      have hm := measurable_past hY k
      have hm' := measurable_past hY' k
      have hj : P.map (fun x => (past Y k x,Y k x)) = P'.map (fun x => (past Y' k x,Y' k x)) := by
        apply Measure.ext_prod
        intro U B hU hB
        rw [Measure.map_apply (hm.prodMk (hY k)) (hU.prod hB),
          Measure.map_apply (hm'.prodMk (hY' k)) (hU.prod hB)]
        change P (past Y k ⁻¹' U ∩ Y k ⁻¹' B) = P' (past Y' k ⁻¹' U ∩ Y' k ⁻¹' B)
        rw [(h k B hB).2 _ ((comap_measurable _) hU), (h' k B hB).2 _ ((comap_measurable _) hU)]
        have hmK : Measurable (fun z => K k z B) := (Measure.measurable_coe hB).comp (hK k)
        rw [← setLIntegral_map hU hmK hm, ← setLIntegral_map hU hmK hm', ih]
      rw [append_past, append_past, ← Measure.map_map (measurable_appendObservation k) (hm.prodMk (hY k)),
        ← Measure.map_map (measurable_appendObservation k) (hm'.prodMk (hY' k)), hj]
  refine ⟨hprefix, ?_⟩
  have hfinite (I : Finset ℕ) :
      P.map (fun x => I.restrict (fun k => Y k x)) = P'.map (fun x => I.restrict (fun k => Y' k x)) := by
    obtain ⟨n,hn⟩ := I.exists_nat_subset_range
    let restrictPrefix (p : Fin n → E) (i : I) := p ⟨i.val,Finset.mem_range.mp (hn i.property)⟩
    have hm : Measurable restrictPrefix := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    change P.map (restrictPrefix ∘ past Y n) = P'.map (restrictPrefix ∘ past Y' n)
    rw [← Measure.map_map hm (measurable_past hY n), ← Measure.map_map hm (measurable_past hY' n), hprefix]
  have hl := isProjectiveLimit_map (P := P) (measurable_pi_iff.mpr hY).aemeasurable
  simp_rw [hfinite] at hl
  exact hl.unique (isProjectiveLimit_map (P := P') (measurable_pi_iff.mpr hY').aemeasurable)

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω} {P' : Measure Ω'}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {Y' : ℕ → Ω' → Observation S}

/-- A separately sampled reduced process, on any probability space, has exactly
the objective process's observed finite-prefix laws and full infinite-history law. -/
theorem ObjectiveSampling.observedHistoryLaw [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : ObjectiveSampling D R X P β κ v₀) (h' : ReducedSampling D R P' β κ v₀ Y') :
    (∀ k, P.map (past (observed D X) k) = P'.map (past Y' k)) ∧
      P.map (fun x k => observed D X k x) = P'.map (fun x k => Y' k x) := by
  let := h.classDiscrete
  exact history_law_unique P P' _ _ h.observedMeasurable h'.measurable
    (fun _ z => reducedStep D R β (valueAtHistory κ v₀ z))
    (fun k => (measurable_reducedStep D R β).comp (measurable_valueAtHistory κ v₀ k))
    h.observedStepLaw h'.stepLaw

end CQL.Probability
