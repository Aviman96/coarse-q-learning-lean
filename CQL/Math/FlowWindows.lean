module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith

/-!
# Comparing invariant orbits on bounded time windows

December C.2 and C.3. Only the perturbed starting sets must be
forward invariant. The benchmark evolves from the same initial states.
Its image of a compact time window supplies a common compact set for
the comparison, even if the benchmark leaves the initial set.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Filter Set
open scoped Topology NNReal

private theorem gronwall_mono {L : ℝ} (hl : 0 ≤ L) {δ : ℝ} (hd : 0 ≤ δ)
    {t T : ℝ} (ht : t ≤ T) : gronwallBound 0 L δ t ≤ gronwallBound 0 L δ T := by
  by_cases h : L = 0
  · rw [h,gronwallBound_K0]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ht hd) _
  simp only [gronwallBound_of_K_ne_0 h, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hl)) le_rfl) (div_nonneg hd hl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι} {U D : Set E} {F : E → E} {G : ι → E → E}
variable {Φ : ι → ℝ → E → E} {Ψ : ℝ → E → E} {K : ι → Set E}

theorem flow_windows (hD : IsCompact D) (hud : D ⊆ U)
    (hF : ∀ x ∈ U, ContDiffAt ℝ 1 F x)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (h0 : ∀ x ∈ D, Ψ 0 x = x)
    (hsol : ∀ x ∈ D, IsIntegralCurveOn (fun t => Ψ t x) (fun _ => F) (Ici 0))
    (hpos : ∀ x ∈ D, ∀ t ≥ 0, Ψ t x ∈ U)
    (hs : ∀ i, K i ⊆ D)
    (hg0 : ∀ i, ∀ x ∈ K i, Φ i 0 x = x)
    (hgsol : ∀ i, ∀ x ∈ K i,
      IsIntegralCurveOn (fun t => Φ i t x) (fun _ => G i) (Ici 0))
    (hinv : ∀ i, ∀ t ≥ 0, MapsTo (Φ i t) (K i) (K i))
    (hc : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ D, ‖G i x - F x‖ < ε) :
    ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K i, dist (Φ i t x) (Ψ t x) < ε := by
  intro T _ ε he
  let A := D ∪ (fun p : ℝ × E => Ψ p.1 p.2) '' (Icc 0 T ×ˢ D)
  have hA : IsCompact A := hD.union ((isCompact_Icc.prod hD).image_of_continuousOn
    (hΨ.mono (prod_mono Icc_subset_Ici_self (Subset.refl _))))
  have hloc : LocallyLipschitzOn A F := by
    intro x hx
    have hu : x ∈ U := by
      rcases hx with h | ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
      · exact hud h
      · exact hpos y hy t ht.1
    obtain ⟨L,V,hV,hL⟩ := (hF x hu).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hA
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), gronwallBound 0 L δ T < ε :=
    ((gronwallBound_continuous_ε 0 L T).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa only [gronwallBound_ε0_δ0] using he))
  obtain ⟨δ,hd,hδ⟩ := ((eventually_mem_nhdsWithin).and hh).exists
  filter_upwards [hc δ hd] with i hi
  intro t ht x hx
  have hy := hs i hx
  have f := (hgsol i x hx).mono (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0)
  have g := (hsol x hy).mono (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0)
  have H := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => F) (s := fun _ => A) (εf := δ) (εg := 0)
    (f' := fun a => G i (Φ i a x)) (g' := fun a => F (Ψ a x))
    (fun _ _ => hL) f.continuousOn
    (fun a ha => (f a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun a ha => by rw [dist_eq_norm]; exact (hi _ (hs i (hinv i a ha.1 hx))).le)
    (fun a ha => Or.inl (hs i (hinv i a ha.1 hx))) g.continuousOn
    (fun a ha => (g a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun _ _ => (dist_self _).le)
    (fun a ha => Or.inr ⟨(a,x),⟨Ico_subset_Icc_self ha,hy⟩,rfl⟩)
    (δ := 0) (by simp [hg0 i x hx,h0 x hy]) t ht
  simp only [add_zero,sub_zero] at H
  exact lt_of_le_of_lt (H.trans (gronwall_mono L.property (le_of_lt hd) ht.2)) hδ

end CQL.Isolation
