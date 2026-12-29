module

public import CQL.Math.LogPure
public import CQL.Math.LogIntegralTest

/-!
# The field obstruction from logarithmic trace and degree

A nonzero integral test vector for a pure logarithmic relation gives
a transcendental monomial. Testing the trace identity at that monomial
produces a row whose integral pairing with the test vector is both zero
and nonzero.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent

variable {K : Type} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
  (D : Derivation ℚ K K) (x z : ι → K)

theorem transcendental_monomial
    (hi : LinearIndependent ℤ (fun i => D (x i))) (hnz : ∀ i, z i ≠ 0)
    (hd : ∀ i, D (z i) = z i * D (x i)) {a : ι → ℤ} (ha : a ≠ 0) :
    Transcendental (constants D) (monomial z a) := by
  refine transcendental_of_nonzero D fun h => ha ?_
  have hlog := (logD_eq_zero D _).mpr h
  have he (i : ι) : logD D (z i) = D (x i) := by
    rw [logD,hd,mul_div_cancel_left₀ _ (hnz i)]
  rw [logD_monomial D hnz] at hlog
  simp only [he] at hlog
  exact funext (Fintype.linearIndependent_iff.mp hi a hlog)

theorem impossible_relation [Nonempty ι]
    (ht : LogarithmicRelation ι) (hfg : (⊤ : IntermediateField (constants D) K).FG)
    (hf : FiniteDimensional (IntermediateField.adjoin (constants D) (Set.range z)) K)
    (hi : LinearIndependent ℤ (fun i => D (x i))) (hnz : ∀ i, z i ≠ 0)
    (hd : ∀ i, D (z i) = z i * D (x i)) : False := by
  obtain ⟨c,hc,hr⟩ := pure_log_relation D x z ht hfg hf hi hnz hd
  obtain ⟨a,ha,hpair⟩ := integral_test hc
  have ht' := transcendental_monomial D x z hi hnz hd ha
  obtain ⟨n,_,he,hne⟩ := ht K (constants D) (monomial z a) 0 c z hfg ht' hnz
    (fun δ => by rw [hr δ,Subfield.coe_zero,zero_mul])
  exact hne a rfl (hpair n he)

universe u

theorem obstruction_of_relation (I : Type u) [Fintype I]
    (hr : ∀ (J : Type u) [Fintype J], LogarithmicRelation J) : FieldObstruction I := by
  classical
  intro L _ _ B u v δ hgen hb hn hnz hd hu
  obtain ⟨s,hne,hi,hf⟩ := reduction δ hgen hb hn hnz hd hu
  have : Nonempty s := hne.to_subtype
  exact impossible_relation δ (fun i : s => u i) (fun i : s => v i)
    (hr s) (fg_constants δ hgen hb) hf hi (fun i => hnz i) (fun i => hd i)

end CQL.ExpTangent
