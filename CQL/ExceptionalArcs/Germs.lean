module

public import CQL.ExceptionalArcs.Relations
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rational relations on punctured neighborhoods

December 24, lines 2841–2855. A denominator can vanish at the center.
It suffices that its analytic germ is nonzero. After restricting to a
common punctured neighborhood, a zero relation forces all its analytic
numerators to vanish on the entire connected parameter domain.
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open ExpTangent Filter Set
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {I : Set ℝ} {β : ℝ → Sensitivity} {v : ℝ → Valuation S}

theorem Arc.analytic_evaluate (h : Arc T I β v) (p : MvPolynomial S ℂ) :
    AnalyticOnNhd ℝ (fun t => evaluate p (scaled (β t) (v t))) I := by
  let z (t : ℝ) := complexWeights (scaled (β t) (v t))
  have hz (i : S) : AnalyticOnNhd ℝ (fun t => z t i) I := by
    intro t ht
    have hb : AnalyticAt ℝ (fun q => (β q : ℝ)) t := analyticAt_fst.comp (h.analytic t ht)
    have hv : AnalyticAt ℝ v t := analyticAt_snd.comp (h.analytic t ht)
    have hi : AnalyticAt ℝ (fun q => v q i) t :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).analyticAt _).comp hv
    exact (Complex.ofRealCLM.analyticAt _).comp (hb.fun_mul hi).rexp'
  have hp :=
    (AnalyticOnNhd.aeval_mvPolynomial (f := z) hz p)
  simp only [MvPolynomial.aeval_eq_eval] at hp
  exact hp

/-- A polynomial identity as germs at t₀. In particular the coefficients
may have poles at t₀ and all coordinates of the scaled tuple may be constant. -/
theorem Arc.rational_germ (h : Arc T I β v) {t₀ : ℝ} (ht : t₀ ∈ I)
    (s : Finset ℕ) (p q : ℕ → MvPolynomial S ℂ)
    (hq : ∀ n ∈ s, ¬ ∀ᶠ t in 𝓝 t₀, evaluate (q n) (scaled (β t) (v t)) = 0)
    (hz : ∀ᶠ t in 𝓝[≠] t₀, ∑ n ∈ s,
      (evaluate (p n) (scaled (β t) (v t)) / evaluate (q n) (scaled (β t) (v t))) *
        ((β t : ℝ) : ℂ)^n = 0) :
    ∀ n ∈ s, ∀ t ∈ I, evaluate (p n) (scaled (β t) (v t)) = 0 := by
  have hd : ∀ᶠ t in 𝓝[≠] t₀, ∀ n ∈ s, evaluate (q n) (scaled (β t) (v t)) ≠ 0 :=
    (eventually_all_finset s).mpr fun n hn =>
      (h.analytic_evaluate (q n) t₀ ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (hq n hn)
  have hi := (h.isOpen.eventually_mem ht).filter_mono (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  obtain ⟨U,ho,hu,hsub⟩ := mem_nhdsWithin.mp (hi.and (hd.and hz))
  have hp := h.rational_relation (ho.inter isOpen_compl_singleton)
    (fun _ hx => (hsub hx).1) s p q (fun n hn _ hx => (hsub hx).2.1 n hn)
    (fun _ hx => (hsub hx).2.2)
  intro n hn
  have hv : ∀ᶠ t in 𝓝[≠] t₀, evaluate (p n) (scaled (β t) (v t)) = 0 :=
    mem_nhdsWithin.mpr ⟨U,ho,hu,fun _ hx => hp n hn _ hx⟩
  exact (h.analytic_evaluate (p n)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    h.connected ht hv.frequently

end CQL.ExceptionalArcs
