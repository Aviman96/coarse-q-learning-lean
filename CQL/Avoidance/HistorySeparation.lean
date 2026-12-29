module

public import CQL.Avoidance.JointPaths

/-!
# Separation for the actual shifted cumulative noise

This is uniform in the size and position of the positive cylinder, and
requires excitation only during the first block after the chosen date.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory

variable {Ω I E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℂ}
    {A : ℕ → Set Ω} {C B b : ℝ} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ω → ℕ → E} {L : Obs E} {z : ℂ}

theorem Test.calendar (h : Test P F X Y A C B b)
    (hC : 0 < C) (hB : 0 < B) (hb : 0 < b) (hz : 0 < z.re) (κ : Prior I)
    (hu : ∀ ω k, L (u ω (k+1) - u ω k) = (commonGain κ k : ℂ) * X k ω) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1/2 ∧
      ∀ {n T : ℕ} {U G : Set Ω}, 0 < n → priorMass κ ≤ n → n ≤ T →
        MeasurableSet[F n] U → 0 < P.real U →
        (∀ k ≥ n, P.real (U ∩ (A k)ᶜ) ≤ P.real U / 4) →
        MeasurableSet G → P.real (U ∩ Gᶜ) ≤ η * P.real U →
        ∃ i ∈ U ∩ G, ∃ j ∈ U ∩ G,
          ε*scale n < dist
            (observedSum (mesh κ n) z L (shiftedNoise u n i) T)
            (observedSum (mesh κ n) z L (shiftedNoise u n j) T) := by
  obtain ⟨ε,hε,η,hη,hη',hs⟩ := test_separation (Ω := Ω) hC hB hb (fraction_pos z)
  refine ⟨ε,hε,η,hη,hη',?_⟩
  intro n T U G hn hκ ht hU hp ha hG hg
  have he : U ∩ (U ∩ G)ᶜ = U ∩ Gᶜ := by ext ω; simp; tauto
  have he' : P.real (U ∩ (U ∩ G)ᶜ) ≤ η * P.real U := by rwa [he]
  obtain ⟨i,hi,j,hj,hij⟩ := hs (h.later n) hU hp (scale_pos hn)
    (coefficient_upper κ hz hn) (coefficient_lower κ hz hn hκ) ht
    (fun k _ => ha _ (Nat.le_add_right n k)) ((F.le n _ hU).inter hG) he'
  rw [restarted_sum z hu,restarted_sum z hu] at hij
  exact ⟨i,hi,j,hj,hij⟩

end CQL.Avoidance
