module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An obstruction to contracting a periodic plane velocity through nonzero vectors

For the geometric step in Appendix F.3 (24 December 2026, PDF p. 109,
lines 6309–6318). The covering homotopy property of the complex exponential
gives a direct proof. A change of sign after half a period forces a nonzero
increment of any continuous logarithm over a full period.
-/

@[expose] public section
noncomputable section

open scoped unitInterval
namespace CQL

private def planeToComplex : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

/-- A periodic logarithm at one end extends to the other end of a periodic
homotopy in the punctured plane. The period is preserved by uniqueness of
the lift with the prescribed initial value. -/
private theorem periodic_log_extend {T : ℝ} (f : I × ℝ → ℝ × ℝ)
    (hc : Continuous f) (hn : ∀ x, f x ≠ 0)
    (hp : ∀ s, Function.Periodic (fun t => f (s, t)) T)
    (g : ℝ → ℂ) (hg : Continuous g) (hgp : Function.Periodic g T)
    (hg0 : ∀ t, Complex.exp (g t) = planeToComplex (f (0, t))) :
    ∃ l : ℝ → ℂ, Continuous l ∧ Function.Periodic l T ∧
      ∀ t, Complex.exp (l t) = planeToComplex (f (1, t)) := by
  let H : C(I × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨planeToComplex (f x), (map_ne_zero_iff planeToComplex
      planeToComplex.injective).mpr (hn x)⟩,
      (planeToComplex.continuous.comp hc).subtype_mk _⟩
  let G : C(ℝ, ℂ) := ⟨g, hg⟩
  let p := fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})
  have h0 : ∀ t, H (0, t) = p (G t) := fun t => Subtype.ext (hg0 t).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy H G h0
  have hL : p ∘ L = H := Complex.isCoveringMap_exp.liftHomotopy_lifts H G h0
  have hL0 : ∀ t, L (0, t) = g t := Complex.isCoveringMap_exp.liftHomotopy_zero H G h0
  refine ⟨fun t => L (1, t), by fun_prop, ?_,
    fun t => congrArg Subtype.val (congrFun hL (1, t))⟩
  intro t
  have he : (fun s => L (s, t + T)) = (fun s => L (s, t)) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
    · funext s
      exact (congrFun hL (s, t + T)).trans
        ((Subtype.ext (congrArg planeToComplex (hp s t))).trans (congrFun hL (s, t)).symm)
    · exact (hL0 _).trans ((hgp t).trans (hL0 _).symm)
  exact congrFun he 1

/-- A nonzero vector that changes sign at each half-period cannot have
a continuous logarithm of the full period. -/
private theorem no_periodic_log_antipodal {T : ℝ} {f : ℝ → ℝ × ℝ}
    (ha : ∀ t, f (t + T / 2) = -f t)
    {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g T)
    (hf : ∀ t, Complex.exp (g t) = planeToComplex (f t)) : False := by
  let d (t : ℝ) := g (t + T / 2) - g t
  have hd (t) : Complex.exp (d t) = -1 := by
    unfold d
    rw [Complex.exp_sub, hf, ha, map_neg, ← hf, neg_div,
      div_self (Complex.exp_ne_zero _)]
  have he : d (T / 2) = d 0 :=
    Complex.isCoveringMap_exp.const_of_comp (g := d) (by unfold d; fun_prop)
      (fun x y => Subtype.ext ((hd x).trans (hd y).symm)) _ _
  have h0 : d 0 = 0 := by
    apply neg_eq_self.mp
    unfold d at he ⊢
    simpa only [add_halves, hp.eq, zero_add, neg_sub] using he
  have heq := hd 0
  rw [h0, Complex.exp_zero] at heq
  exact one_ne_zero (neg_eq_self.mp heq.symm)

/-- Averaging the velocity gives joint continuity all the way to chords
of zero duration. -/
private def averageVelocity (v : ℝ → ℝ × ℝ) (h t : ℝ) : ℝ × ℝ :=
  ∫ u in (0 : ℝ)..1, v (t + h * u)

private theorem averageVelocity_zero (v : ℝ → ℝ × ℝ) (t : ℝ) :
    averageVelocity v 0 t = v t := by
  simp [averageVelocity]

private theorem averageVelocity_eq {γ v : ℝ → ℝ × ℝ}
    (hd : ∀ t, HasDerivAt γ (v t) t) (hc : Continuous v)
    {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    averageVelocity v h t = h⁻¹ • (γ (t + h) - γ t) := by
  unfold averageVelocity
  rw [intervalIntegral.integral_comp_add_mul v hh, mul_zero, mul_one, add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]

/-- Suppose a closed C¹ plane curve has no coincident points within one
period. Every periodic homotopy from a constant vector to the velocity
has a zero. The parameter of the homotopy is in the closed unit interval. -/
theorem periodic_planar_homotopy_zero {γ v : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic γ T)
    (hs : ∀ t h : ℝ, h ∈ Set.Ioo 0 T → γ (t + h) ≠ γ t)
    (hd : ∀ t, HasDerivAt γ (v t) t) (hc : Continuous v)
    (f : I × ℝ → ℝ × ℝ) (hf : Continuous f)
    (hfp : ∀ s, Function.Periodic (fun t => f (s, t)) T)
    {b : ℝ × ℝ} (hf0 : ∀ t, f (0, t) = b) (hf1 : ∀ t, f (1, t) = v t) :
    ∃ x, f x = 0 := by
  by_contra! hne
  have hb : planeToComplex b ≠ 0 :=
    (map_ne_zero_iff planeToComplex planeToComplex.injective).mpr
      (by rw [← hf0 0]; exact hne _)
  obtain ⟨g, hg, hgp, hgv⟩ := periodic_log_extend f hf hne hfp
    (fun _ => Complex.log (planeToComplex b)) continuous_const (fun _ => rfl)
    (fun t => by rw [hf0 t, Complex.exp_log hb])
  have hvp : Function.Periodic v T := fun t => by
    rw [← hf1 (t + T), ← hf1 t]
    exact hfp 1 t
  let A (x : I × ℝ) := averageVelocity v (x.1.val * (T / 2)) x.2
  have hAc : Continuous A := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : I × ℝ) (u : ℝ) => v (x.2 + x.1.val * (T / 2) * u))
    unfold Function.uncurry
    fun_prop
  have hA0 (t : ℝ) : A (0, t) = v t := by simp [A, averageVelocity_zero]
  have hAn : ∀ x, A x ≠ 0 := by
    rintro ⟨s, t⟩
    rcases eq_or_lt_of_le s.property.1 with h | h
    · have h0 : s = 0 := Subtype.ext h.symm
      rw [h0, hA0, ← hf1 t]
      exact hne _
    · have hh : s.val * (T / 2) ∈ Set.Ioo 0 T :=
        ⟨mul_pos h (half_pos hT),
          (mul_le_of_le_one_left (half_pos hT).le s.property.2).trans_lt
            (half_lt_self hT)⟩
      change averageVelocity v _ _ ≠ 0
      rw [averageVelocity_eq hd hc hh.1.ne']
      exact smul_ne_zero (inv_ne_zero hh.1.ne') (sub_ne_zero.mpr (hs t _ hh))
  have hAp (s) : Function.Periodic (fun t => A (s, t)) T := by
    intro t
    have hh (h u : ℝ) : v (t + T + h * u) = v (t + h * u) := by
      rw [add_right_comm, hvp _]
    simp only [A, averageVelocity, hh]
  obtain ⟨l, hl, hlp, hlA⟩ := periodic_log_extend A hAc hAn hAp g hg hgp
    (fun t => by rw [hgv, hf1, hA0])
  apply no_periodic_log_antipodal (f := fun t => A (1, t)) _ hl hlp hlA
  intro t
  have hA1 (u : ℝ) : A (1, u) = (T / 2)⁻¹ • (γ (u + T / 2) - γ u) := by
    simpa [A] using averageVelocity_eq hd hc (half_pos hT).ne' u
  rw [hA1, hA1, add_assoc, add_halves, hp t, ← smul_neg, neg_sub]

end CQL
