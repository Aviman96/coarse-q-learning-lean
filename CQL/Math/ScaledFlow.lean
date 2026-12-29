module

public import CQL.Math.ContainedFlow
public import CQL.Math.UniformGraph
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Uniform convergence of flows in a fixed observation window

Use the same compact support cutoff at every scale. The field is unchanged
where the return will take place. Separate bumps in the coordinates avoid
any differentiability requirement on the maximum norm.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Filter Metric CQL.Persistence
open scoped Topology

variable {R : ℝ} {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}

/-- A fixed compact cutoff leaves the dynamics on the smaller square unchanged. -/
theorem cutoff (hR : 0 < R) :
    ∃ c : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 c ∧
      (∀ z ∈ closedBall 0 R, c z = 1) ∧ (∀ z ∉ closedBall 0 (R+1), c z = 0) := by
  let f : ContDiffBump (0:ℝ) := ⟨R,R+1,hR,lt_add_one R⟩
  refine ⟨fun z => f z.1 * f z.2,
    (f.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),?_,?_⟩
  · intro z hz
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hz
    exact (congrArg₂ (· * ·) (f.one_of_mem_closedBall hz.1)
      (f.one_of_mem_closedBall hz.2)).trans (one_mul _)
  · intro z hz
    rw [mem_closedBall,Prod.dist_eq,not_le,lt_max_iff] at hz
    change f z.1 * f z.2 = 0
    rcases hz with h|h
    · rw [f.zero_of_le_dist h.le,zero_mul]
    · rw [f.zero_of_le_dist h.le,mul_zero]

/-- Joint continuity only at the critical parameter suffices for
convergence in finite time, uniformly in the initial point. -/
theorem window (hR : 0 < R) (hf : ∀ s, ContDiff ℝ 1 (F s))
    (hc : ∀ x, ContinuousAt (fun p : (ℝ × ℝ) × ℝ => F p.2 p.1) (x,0)) :
    ∃ (G : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (Φ : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)),
      (∀ s, ContDiff ℝ 1 (G s)) ∧ (∀ s, EqOn (G s) (F s) (closedBall 0 R)) ∧
      (∀ s, Forward (closedBall 0 (R+1)) (G s) (Φ s)) ∧
      ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ),
        ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall 0 (R+1), dist (Φ s t x) (Φ 0 t x) < ε := by
  obtain ⟨c,hd,h₁,h₀⟩ := cutoff hR
  let G (s : ℝ) (x : ℝ × ℝ) := c x • F s x
  let D : Set (ℝ × ℝ) := closedBall 0 (R+1)
  have hk : IsCompact D := isCompact_closedBall _ _
  have hg (s) : ContDiff ℝ 1 (G s) := hd.smul (hf s)
  have he (s) : EqOn (G s) (F s) (closedBall 0 R) := by
    intro x hx
    simp [G,h₁ x hx]
  have hz (s) (x) (hx : x ∉ D) : G s x = 0 := by simp [G,h₀ x hx]
  choose Φ hΦ using fun s => forward_of_cutoff hk (hg s) (hz s)
  refine ⟨G,Φ,hg,he,hΦ,?_⟩
  have h0 := hΦ 0
  refine Isolation.flow_windows (K := fun _ => D) (G := G) (Φ := Φ) (F := G 0)
    hk (Subset.refl D) (fun _ _ => (hg 0).contDiffAt)
    (h0.continuous hk (fun _ _ => (hg 0).contDiffAt)) h0.zero (fun x hx => (h0.sol x hx).curve)
    (fun _ hx t ht => h0.maps t ht hx) (fun _ => Subset.refl _)
    (fun i => (hΦ i).zero) (fun i x hx => ((hΦ i).sol x hx).curve) (fun i => (hΦ i).maps) ?_
  intro ε hε
  apply compact_test hk
  intro x _
  rw [← nhds_prod_eq]
  have h : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => ‖G p.2 p.1 - G 0 p.1‖) (x,0) :=
    (((hd.continuous.continuousAt.comp continuousAt_fst).smul (hc x)).sub
      ((hg 0).continuous.continuousAt.comp continuousAt_fst)).norm
  exact h.eventually (gt_mem_nhds (by simpa using hε))

end CQL.PlanarReturn
