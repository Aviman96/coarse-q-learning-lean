module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Forward continuation in a compact set

Appendix A, Lemma A.2, pp. 48–49, uses the compact set trapping a forward solution
inside the smooth domain of its vector field. The continuation argument below works
in any complete real normed space and only requires trapping for solutions from the
given starting point.
-/

public section

open Set
open scoped Topology

namespace CQL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- There is a solution from `x` at time `a` on the closed interval `[a,b]`. -/
private def ExistsSolutionOn (F : E → E) (x : E) (a b : ℝ) : Prop :=
  ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ (fun _ => F) (Icc a b)

private theorem ExistsSolutionOn.restrict {F : E → E} {x : E} {a b c : ℝ}
    (h : ExistsSolutionOn F x a c) (hle : b ≤ c) : ExistsSolutionOn F x a b := by
  obtain ⟨γ, hx, hγ⟩ := h
  exact ⟨γ, hx, hγ.mono (Icc_subset_Icc_right hle)⟩

private theorem integralCurveOn_congr {F : E → E} {s : Set ℝ} {γ η : ℝ → E}
    (hγ : IsIntegralCurveOn γ (fun _ => F) s) (heq : EqOn η γ s) :
    IsIntegralCurveOn η (fun _ => F) s := by
  intro t ht
  rw [heq ht]
  exact (hγ t ht).congr_of_mem (fun _ hu => heq hu) ht

/-- On a closed set the within-derivative at an exterior point is unrestricted. -/
private theorem integralCurveOn_closed_deriv {F : E → E} {s : Set ℝ} {γ : ℝ → E}
    (hs : IsClosed s) (hγ : IsIntegralCurveOn γ (fun _ => F) s) (t : ℝ) :
    HasDerivWithinAt γ (F (γ t)) s t := by
  by_cases ht : t ∈ s
  · exact hγ t ht
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_notMem_closure (by rwa [hs.closure_eq]))

/-- Concatenation works at the common endpoint because the two derivatives equal
`F` at the same state there. -/
private theorem append_solution {F : E → E} {γ : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc a b))
    (hnext : ExistsSolutionOn F (γ b) b c) : ExistsSolutionOn F (γ a) a c := by
  obtain ⟨η, hηb, hη⟩ := hnext
  let ξ (t : ℝ) := if t ≤ b then γ t else η t
  have hleft : EqOn ξ γ (Icc a b) := fun t ht => ite_eq_left ht.2
  have hright : EqOn ξ η (Icc b c) := by
    intro t ht
    obtain rfl | hbt := eq_or_lt_of_le ht.1
    · simpa [ξ] using hηb.symm
    · exact ite_eq_right hbt.not_ge
  refine ⟨ξ, hleft ⟨le_rfl, hab⟩, ?_⟩
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  intro t _
  exact (integralCurveOn_closed_deriv isClosed_Icc (integralCurveOn_congr hγ hleft) t).union
    (integralCurveOn_closed_deriv isClosed_Icc (integralCurveOn_congr hη hright) t)

/-- Compare solutions in a common Lipschitz set, including their initial endpoint. -/
private theorem eqOn_solutions {F : E → E} {K : Set E} {L : NNReal} {a b : ℝ}
    {γ η : ℝ → E} (hL : LipschitzOnWith L F K)
    (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc a b)) (hγK : MapsTo γ (Icc a b) K)
    (hη : IsIntegralCurveOn η (fun _ => F) (Icc a b)) (hηK : MapsTo η (Icc a b) K)
    (hinit : γ a = η a) : EqOn γ η (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K) (fun _ _ => hL)
    hγ.continuousOn (fun t ht => (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht => hγK (Ico_subset_Icc_self ht))
    hη.continuousOn (fun t ht => (hη t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ ht => hηK (Ico_subset_Icc_self ht)) hinit

/-- Picard–Lindelöf supplies a positive lifespan on a neighborhood of each starting
point. A finite cover of `K` gives a common positive lifespan. -/
private theorem uniform_lifespan [CompleteSpace E] {F : E → E} {K : Set E} (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffAt ℝ 1 F y) :
    ∃ d > (0 : ℝ), ∀ x ∈ K, ∀ a : ℝ, ExistsSolutionOn F x a (a + d) := by
  let P (s : Set E) := ∃ d > (0 : ℝ), ∀ x ∈ s, ∀ a : ℝ, ExistsSolutionOn F x a (a + d)
  apply hK.induction_on (p := P)
  · exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩
  · rintro s t hst ⟨d, hd, h⟩
    exact ⟨d, hd, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨d, hd, h⟩ ⟨e, he, h'⟩
    refine ⟨min d e, lt_min hd he, ?_⟩
    rintro x (hx | hx) a
    · exact (h x hx a).restrict (add_le_add_right (min_le_left d e) a)
    · exact (h' x hx a).restrict (add_le_add_right (min_le_right d e) a)
  · intro y hy
    obtain ⟨d, hd, _, r, _, _, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one (hF y hy)
    refine ⟨Metric.closedBall y r,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.mpr hr)),
      d, hd, ?_⟩
    intro x hx a
    obtain ⟨γ, hγa, hγ⟩ := (hpl a).exists_eq_forall_mem_Icc_hasDerivWithinAt hx
    refine ⟨γ, hγa, ?_⟩
    exact (show IsIntegralCurveOn γ (fun _ => F) (Icc (a - d) (a + d)) from hγ).mono
      (Icc_subset_Icc_left (sub_le_self a hd.le))

/-- Extend by the common lifespan, using trapping only after each finite window
has been constructed. -/
private theorem exists_finite_windows {F : E → E} {K : Set E} {q : E} (hq : q ∈ K)
    {d : ℝ} (hd : 0 < d) (hstep : ∀ x ∈ K, ∀ a : ℝ, ExistsSolutionOn F x a (a + d))
    (htrap : ∀ (b : ℝ), 0 ≤ b → ∀ γ : ℝ → E, γ 0 = q →
      IsIntegralCurveOn γ (fun _ => F) (Icc 0 b) → MapsTo γ (Icc 0 b) K) :
    ∀ b : ℝ, ExistsSolutionOn F q 0 b := by
  have chain (n : ℕ) : ExistsSolutionOn F q 0 (n • d) := by
    induction n with
    | zero =>
      simpa using (hstep q hq 0).restrict (b := 0) (by simpa using hd.le)
    | succ n ih =>
      obtain ⟨γ, hγ0, hγ⟩ := ih
      have ha : 0 ≤ n • d := nsmul_nonneg hd.le n
      have hlast := htrap _ ha γ hγ0 hγ (show n • d ∈ Icc 0 (n • d) from ⟨ha, le_rfl⟩)
      have h := append_solution ha (le_add_of_nonneg_right hd.le) hγ (hstep _ hlast _)
      simpa only [succ_nsmul, hγ0] using h
  intro b
  obtain ⟨n, hn⟩ := exists_lt_nsmul hd b
  exact (chain n).restrict hn.le

variable [CompleteSpace E]

/-- An autonomous field has a unique forward solution from `q` if every
existing finite-window solution from `q` stays in a compact set `K` on which
the field is `C¹` in the ambient space. Uniqueness is equality on `[0,∞)`. -/
theorem exists_unique_forward_of_compact (F : E → E) (K : Set E) (q : E)
    (hK : IsCompact K) (hq : q ∈ K) (hF : ∀ y ∈ K, ContDiffAt ℝ 1 F y)
    (htrap : ∀ (b : ℝ), 0 ≤ b → ∀ γ : ℝ → E, γ 0 = q →
      IsIntegralCurveOn γ (fun _ => F) (Icc 0 b) → MapsTo γ (Icc 0 b) K) :
    ∃ γ : ℝ → E, γ 0 = q ∧ IsIntegralCurveOn γ (fun _ => F) (Ici 0) ∧
      ∀ η : ℝ → E, η 0 = q → IsIntegralCurveOn η (fun _ => F) (Ici 0) →
        EqOn η γ (Ici 0) := by
  have hloc : LocallyLipschitzOn K F := by
    intro x hx
    obtain ⟨L, U, hU, hL⟩ := (hF x hx).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hloc
  have agree {b : ℝ} {γ η : ℝ → E} (hb : 0 ≤ b)
      (hγ0 : γ 0 = q) (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc 0 b))
      (hη0 : η 0 = q) (hη : IsIntegralCurveOn η (fun _ => F) (Icc 0 b)) :
      EqOn γ η (Icc 0 b) :=
    eqOn_solutions hL hγ (htrap b hb γ hγ0 hγ) hη (htrap b hb η hη0 hη) (hγ0.trans hη0.symm)
  obtain ⟨d, hd, hstep⟩ := uniform_lifespan hK hF
  choose γ hγ0 hγ using exists_finite_windows hq hd hstep htrap
  let Γ (t : ℝ) := γ (t + 1) t
  have hmatch (b : ℝ) : EqOn Γ (γ b) (Icc 0 b) := by
    intro t ht
    exact agree ht.1 (hγ0 (t + 1)) ((hγ (t + 1)).mono (Icc_subset_Icc_right (lt_add_one t).le))
      (hγ0 b) ((hγ b).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  have hΓ : IsIntegralCurveOn Γ (fun _ => F) (Ici 0) := by
    intro t ht
    have hnear := integralCurveOn_congr (hγ (t + 1)) (hmatch (t + 1))
    apply (hnear t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t))
  have hΓ0 : Γ 0 = q := hγ0 _
  refine ⟨Γ, hΓ0, hΓ, ?_⟩
  intro η hη0 hη t ht
  exact agree ht hη0 (hη.mono Icc_subset_Ici_self) hΓ0 (hΓ.mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩

end CQL
