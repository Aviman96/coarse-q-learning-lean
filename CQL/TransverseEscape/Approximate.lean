module

public import CQL.TransverseEscape.Transform

/-!
# Approximate invariance for an Euler step

December 24, Appendix A, lines 2585–2591.
At a fixed positive step the transform contracts uniform differences of
values. Stop iterating once the error is at most the square of the step.
The derivative bounds are inherited from every finite iterate.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {f : U × Z → U} {g : U × Z → Z} {R : U →L[ℝ] U} {S : Z →L[ℝ] Z}
    {d L K M V h : ℝ} {φ ψ : Z → U}

theorem difference (hf : Small f g d L K) (hr : StepBounds R S h d)
    (hc : Bound φ 1 M) {a : ℝ} (ha : ∀ z, ‖φ z - ψ z‖ ≤ a) (z : Z) :
    ‖transform f g R S h φ z - transform f g R S h ψ z‖ ≤
      ((1+7*d*h)⁻¹*(1+d*h/2))*a := by
  have hd := hf.pos
  have hh := hr.pos
  have hb : ‖graphMap φ z - graphMap ψ z‖ ≤ a := by
    rw [Prod.norm_def]
    change max ‖φ z - ψ z‖ ‖z-z‖ ≤ a
    rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    exact ha z
  have he : ‖stepMap g S h φ z - stepMap g S h ψ z‖ ≤ h*(d/4*a) := by
    rw [stepMap, stepMap, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left ((hf.second.lip _ _).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) hh.le
  let x := stepMap g S h φ z
  let y := stepMap g S h ψ z
  have hx : ‖φ x - ψ y‖ ≤ h*(d/4*a) + a := by
    rw [← sub_add_sub_cancel (φ x) (φ y) (ψ y)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ha y))
    simpa only [one_mul] using (hc.lip x y).trans (mul_le_mul_of_nonneg_left he zero_le_one)
  have hy : ‖h • f (graphMap φ z) - h • f (graphMap ψ z)‖ ≤ h*(d/4*a) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left ((hf.first.lip _ _).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) hh.le
  unfold transform
  rw [← map_sub, sub_sub_sub_comm, mul_assoc]
  refine (R.le_opNorm _).trans (mul_le_mul hr.fast ?_ (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- Uniform approximation to the graph equation. The contraction is
only used for values. Uniformly Lipschitz derivatives are retained. -/
theorem approximate (hf : Small f g d L K) (hr : StepBounds R S h d)
    (hm : 0 ≤ M) (hl : 2*L ≤ d*M) (hv : K ≤ 7*d*V) (hv' : 0 ≤ V) :
    ∃ φ : Z → U, Candidate φ M V ∧
      ∀ z, ‖φ z - transform f g R S h φ z‖ ≤ h^2 := by
  have hd := hf.pos
  have hh := hr.pos
  let q := (1+7*d*h)⁻¹*(1+d*h/2)
  have hp : 0 ≤ q := by unfold q; positivity
  have hq : q < 1 := by
    unfold q
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith only [mul_pos hd hh]
  have seq (n : ℕ) : ∃ φ : Z → U, Candidate φ M V ∧
      ∀ z, ‖φ z - transform f g R S h φ z‖ ≤ q^n * V := by
    induction n with
    | zero =>
      have hc : Candidate (fun _ : Z => (0 : U)) M V :=
        ⟨Bound.zero_map zero_le_one hm, fun _ => by simpa using hv', rfl, by simp⟩
      refine ⟨_, hc, fun z => ?_⟩
      simpa only [pow_zero, one_mul, zero_sub, norm_neg] using
        (next_graph hf hr hm hl hv hc).size z
    | succ n ih =>
      obtain ⟨φ, hφ, ha⟩ := ih
      refine ⟨_, next_graph hf hr hm hl hv hφ, fun z => ?_⟩
      rw [pow_succ', mul_assoc]
      exact difference hf hr hφ.bounds ha z
  have ht : Tendsto (fun n : ℕ => q^n * V) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).mul_const V
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < h^2 by positivity))).exists
  obtain ⟨φ, hφ, ha⟩ := seq n
  exact ⟨φ, hφ, fun z => (ha z).trans (le_of_lt hn)⟩

end CQL.TransverseEscape
