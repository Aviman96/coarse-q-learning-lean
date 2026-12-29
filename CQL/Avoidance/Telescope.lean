module

public import CQL.Avoidance.Observation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A uniform finite-window restriction on paths staying near the root

We compare two solutions with potentially different initial states.
The innovations are supplied as partial sums starting at the left of the
window. There is no assumption of symmetry or bounded individual shocks.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Path (F : E → E) (p : E) (r : ℝ) (a : ℕ → ℝ) (T : ℕ) (ρ : ℝ)
    (x u : ℕ → E) : Prop where
  confined : ∀ k ≤ T, dist (x k) p < r
  small : ∀ k ≤ T, ‖u k‖ ≤ ρ
  step : ∀ k < T, x (k+1) - u (k+1) = x k - u k + a k • F (x k)

variable {F : E → E} {p : E} {r : ℝ} {a : ℕ → ℝ} {T : ℕ} {ρ : ℝ}
    {x y u v : ℕ → E} {A : E →L[ℝ] E} {z : ℂ} {L : Obs E}

theorem Path.compare (h : Path F p r a T ρ x u) (g : Path F p r a T ρ y v)
    {η : ℝ} (hd : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖F x - F y - A (x-y)‖ ≤ η * ‖x-y‖)
    (hi : dist (x 0) (y 0) ≤ 2 * ρ) : Comparison A.toLinearMap a T η (2*ρ) (x-y) (u-v) := by
  refine ⟨by rwa [Pi.sub_apply,← dist_eq_norm],fun k hk => ?_,fun k hk => ?_⟩
  · rw [Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.small k hk) (g.small k hk))
  · refine ⟨_,hd (x k) (h.confined k hk.le) (y k) (g.confined k hk.le),?_⟩
    simp only [Pi.sub_apply,ContinuousLinearMap.coe_coe,add_sub_cancel,smul_sub]
    rw [sub_sub_sub_comm,h.step k hk,g.step k hk]
    abel

theorem Path.terminal (h : Path F p r a T ρ x u) (g : Path F p r a T ρ y v) :
    ‖(x-y) T‖ ≤ 2*r := by
  rw [Pi.sub_apply,← dist_eq_norm,two_mul]
  exact (dist_triangle_right _ _ p).trans
    (add_le_add (h.confined T le_rfl).le (g.confined T le_rfl).le)

variable [FiniteDimensional ℝ E]

theorem path_diameter (hF : HasStrictFDerivAt F A p)
    (hp : 0 < z.re) (hL : ∀ w, L (A w) = z * L w)
    {M ε : ℝ} (hm : 0 < M) (he : 0 < ε) :
    ∃ r > 0, ∃ δ > 0, ∃ θ > 0, ∀ {a : ℕ → ℝ} {t : ℝ},
      0 < t → (∀ k, 0 < a k) → (∀ k, a k < δ) →
      Tendsto (fun k => ∑ j ∈ Finset.range k, a j) atTop atTop →
      ∀ᶠ T in atTop, ∀ {x y u v : ℕ → E}, Path F p r a T (M*t) x u →
        Path F p r a T (M*t) y v → dist (x 0) (y 0) ≤ θ*t →
        dist (observedSum a z L u T) (observedSum a z L v T) ≤ ε*t := by
  obtain ⟨c,hc,_,η,hη,δ,hδ,θ,hθ,hb,h⟩ := noise_diameter A.toLinearMap hp hL
    (mul_pos two_pos hm) he
  obtain ⟨s,hs,hh⟩ := hF.approximates_deriv_on_nhds (c := ⟨η,hη.le⟩) (Or.inr hη)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r,hr,δ,hδ,θ,hθ,?_⟩
  intro a t ht ha hd hu
  have hw : Tendsto (fun T => discount a c T * (2*r)) atTop (𝓝 0) := by
    simpa using (discount_tendsto hc ha hu).mul_const (2*r)
  filter_upwards [hw.eventually (gt_mem_nhds (mul_pos hθ ht))] with T hT
  intro x y u v hx hy hi
  rw [dist_eq_norm,← observed_sub]
  have hb' := hi.trans (mul_le_mul_of_nonneg_right hb ht.le)
  rw [mul_assoc] at hb'
  have hg := hx.compare hy (A := A) (η := η)
    (fun i hi j hj => hh i (hr' hi) j (hr' hj)) hb'
  rw [← mul_assoc] at hg
  exact h ht.le ha hd hg (by rwa [Pi.sub_apply,← dist_eq_norm])
    ((mul_le_mul_of_nonneg_left (hx.terminal hy) (discount_pos hc ha T).le).trans hT.le)

end CQL.Avoidance
