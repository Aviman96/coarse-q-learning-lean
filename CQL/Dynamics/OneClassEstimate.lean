module

public import CQL.Dynamics.OneClassConvergence
public import CQL.Dynamics.PayoffClipping
public import CQL.Dynamics.CorrectiveAssessment
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! F.10 and G.1, physical pp. 103–105. The strict negative derivative of the
exceptional scalar drift yields exponential decay from nearby valuations. The
other coordinates decay at their actual positive adjustment rates. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology
namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

private theorem scalar_inward {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt f d x) (neg : d < 0) (zero : f x = 0) :
    ∃ r > 0, ∃ m > 0, ∀ y, |y-x| < r → (x < y → f y ≤ -m*(y-x)) ∧ (y < x → -f y ≤ -m*(x-y)) := by
  have near := hd.tendsto_slope.eventually_lt_const (show d < d/2 by linarith)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp near
  refine ⟨r,hr,-(d/2),by linarith,fun y hy => ⟨fun pos => ?_,fun neg => ?_⟩⟩
  · have H := h ⟨hy,(show y ≠ x from pos.ne')⟩
    change slope f x y < d/2 at H
    simp only [slope_fun_def_field,zero,sub_zero] at H
    simpa using ((div_lt_iff₀ (sub_pos.mpr pos)).mp H).le
  · have H := h ⟨hy,(show y ≠ x from neg.ne)⟩
    change slope f x y < d/2 at H
    simp only [slope_fun_def_field,zero,sub_zero] at H
    have H' := (div_lt_iff_of_neg (sub_neg.mpr neg)).mp H
    linarith

private theorem signed_exp_barrier {u du : ℝ → ℝ} {a D t : ℝ} (ht : 0 ≤ t) (h0 : u 0 ≤ D)
    (hd : ∀ s ≥ 0, HasDerivWithinAt u (du s) (Ici 0) s)
    (contact : ∀ s ≥ 0, u s = Real.exp (-(a*s))*D → du s < -(a*(Real.exp (-(a*s))*D))) :
    u t ≤ Real.exp (-(a*t))*D := by
  let B (s : ℝ) := Real.exp (-(a*s))*D
  have dB (s : ℝ) : HasDerivAt B (-(a*B s)) s :=
    (((((hasDerivAt_id s).const_mul a).neg.exp).mul_const D)).congr_deriv (by dsimp [B]; ring)
  exact image_le_of_deriv_right_lt_deriv_boundary
    (HasDerivWithinAt.continuousOn (fun s (hs : s ∈ Icc 0 t) => (hd s hs.1).mono Icc_subset_Ici_self))
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) (B := B) (by simpa [B] using h0) dB
    (fun s hs => contact s hs.1) ⟨ht,le_rfl⟩

/-- The constants control every actual positive-clock valuation path. The
upper clock may be arbitrarily large. The initial bound `D` may be any
strictly positive upper estimate for the actual initial distance. -/
theorem oneClass_exp_estimate {p : Valuation S} (hp : IsSVE T β p) (j : S)
    (constant : ∀ i ≠ j, ∀ v, assessment T β v i = p i) {d : ℝ}
    (hd : HasDerivAt (oneClassField T β j p) d (p j)) (hdneg : d < 0) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∃ C ≥ 1, ∃ α > 0, α ≤ 1/2 ∧
      ∀ (v rate : ℝ → Valuation S),
        (∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s => v s i)
          (rate t i*(assessment T β (v t) i-v t i)) (Ici 0) t) →
        (∀ t ≥ 0, ∀ i, a ≤ rate t i) →
        ∀ D > 0, dist (v 0) p ≤ D → D < δ → ∀ t ≥ 0, dist (v t) p ≤ C*Real.exp (-(α*t))*D := by
  have hzero : oneClassField T β j p (p j) = 0 := by
    simp only [oneClassField,Function.update_eq_self,← (show p = assessment T β p from hp),sub_self]
  obtain ⟨r,hr,m,hm,inward⟩ := scalar_inward hd hdneg hzero
  let L := assessmentDamping T β
  have hL : 0 ≤ L := assessmentDamping_nonneg _ _
  let C := 2+2*L/m
  have hC : 1 ≤ C := by dsimp [C]; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hL) hm.le]
  have Cpos : 0 < C := zero_lt_one.trans_le hC
  have hCL : L ≤ m*C/2 := by dsimp [C]; field_simp [hm.ne']; nlinarith
  let α := min (min a (a*m/4)) (1/2)
  have αpos : 0 < α := lt_min (lt_min ha (by positivity)) (by norm_num)
  have αa : α ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have αm : α < a*m/2 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by nlinarith [mul_pos ha hm]))
  refine ⟨r/C,div_pos hr Cpos,C,hC,α,αpos,min_le_right _ _,fun v rate hv hrate D hD hinit hsmall => ?_⟩
  let E (s : ℝ) := Real.exp (-(α*s))*D
  have Epos (s : ℝ) : 0 < E s := mul_pos (Real.exp_pos _) hD
  have Esmall (s : ℝ) (hs : 0 ≤ s) : E s*C < r := by
    apply ((mul_le_mul_of_nonneg_right (show E s ≤ D from mul_le_of_le_one_left hD.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg αpos.le hs)))) Cpos.le)).trans_lt
    exact (lt_div_iff₀ Cpos).mp hsmall
  have other (s : ℝ) (hs : 0 ≤ s) (i : S) (hi : i ≠ j) : |v s i-p i| ≤ E s := by
    apply (constant_coord_error_le_exp ha hD.le hs ((dist_le_pi_dist _ _ i).trans hinit)
      (fun t ht => by simpa only [constant i hi] using (hv t ht.1 i).mono Icc_subset_Ici_self)
      (fun t ht => hrate t ht.1 i)).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right αa hs))) hD.le
  have variation (s : ℝ) (hs : 0 ≤ s) :
      |(assessment T β (v s) j - v s j) - oneClassField T β j p (v s j)| ≤ L*E s := by
    let w := Function.update p j (v s j)
    have hdiff : ‖v s-w‖ ≤ E s := by
      apply (pi_norm_le_iff_of_nonneg (Epos s).le).mpr
      intro i
      by_cases hi : i = j
      · subst i; simp [w,(Epos s).le]
      · simpa only [Pi.sub_apply,w,Function.update_of_ne hi,Real.norm_eq_abs] using other s hs i hi
    have hb := (norm_le_pi_norm (assessment T β (v s)-assessment T β w) j).trans (assessment_norm_sub_le T β (v s) w)
    change |(assessment T β (v s) j - v s j) - (assessment T β w j - v s j)| ≤ _
    rw [sub_sub_sub_cancel_right]
    exact hb.trans (mul_le_mul_of_nonneg_left hdiff hL)
  have contact (s : ℝ) (hs : 0 ≤ s) {sgn : ℝ} (sign : sgn = 1 ∨ sgn = -1)
      (eq : sgn*(v s j-p j) = E s*C) :
      sgn*(rate s j*(assessment T β (v s) j-v s j)) < -(α*(E s*C)) := by
    have hEC := mul_pos (Epos s) Cpos
    have habs : |v s j-p j| = E s*C := by
      rcases sign with rfl | rfl
      · rw [one_mul] at eq; rw [eq,abs_of_pos hEC]
      · rw [neg_one_mul] at eq; rw [← abs_neg,eq,abs_of_pos hEC]
    have I := inward (v s j) (habs ▸ Esmall s hs)
    have Hv := abs_le.mp (variation s hs)
    have signF : sgn*(assessment T β (v s) j-v s j) ≤ -(m*(E s*C)) + L*E s := by
      rcases sign with rfl | rfl
      · simp only [one_mul] at eq ⊢
        have hI := I.1 (by linarith [hEC]); rw [eq] at hI; linarith
      · simp only [neg_one_mul] at eq ⊢
        have hI := I.2 (by linarith [hEC]); rw [show p j-v s j = E s*C by linarith] at hI; linarith
    have rate' := hrate s hs j
    have shrunk : sgn*(assessment T β (v s) j-v s j) ≤ -(m/2*(E s*C)) := by
      nlinarith only [signF,mul_le_mul_of_nonneg_right hCL (Epos s).le]
    calc
      _ = rate s j*(sgn*(assessment T β (v s) j-v s j)) := by ring
      _ ≤ rate s j*(-(m/2*(E s*C))) := mul_le_mul_of_nonneg_left shrunk (ha.le.trans rate')
      _ ≤ a*(-(m/2*(E s*C))) := mul_le_mul_of_nonpos_right rate' (neg_nonpos.mpr (mul_nonneg (half_pos hm).le hEC.le))
      _ < _ := by nlinarith only [mul_lt_mul_of_pos_right αm hEC]
  intro t ht
  have boundary (sgn : ℝ) (sign : sgn = 1 ∨ sgn = -1) : sgn*(v t j-p j) ≤ E t*C := by
    have bound0 : sgn*(v 0 j-p j) ≤ D := by
      have H := abs_le.mp ((dist_le_pi_dist (v 0) p j).trans hinit)
      rcases sign with rfl | rfl <;> simp only [one_mul,neg_one_mul] <;> linarith
    have H := signed_exp_barrier (a := α) (D := D*C) ht
      (bound0.trans (le_mul_of_one_le_right hD.le hC))
      (fun u hu => ((hv u hu j).sub_const (p j)).const_mul sgn)
      (fun u hu eq => by
        have e : sgn*(v u j-p j) = E u*C := by simpa [E,mul_assoc] using eq
        simpa [E,mul_assoc] using contact u hu sign e)
    simpa only [E,mul_assoc] using H
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |v t i-p i| ≤ _
  rw [show C*Real.exp (-(α*t))*D = E t*C by dsimp [E];ring]
  by_cases hi : i = j
  · subst i
    have h₁ := boundary 1 (.inl rfl)
    have h₂ := boundary (-1) (.inr rfl)
    simpa using abs_le.mpr (show -(E t*C) ≤ v t j-p j ∧ v t j-p j ≤ E t*C by constructor <;> linarith)
  · exact (other t ht i hi).trans (le_mul_of_one_le_right (Epos t).le hC)

end CQL
