module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Regularity and least period of a nonconstant autonomous periodic solution

Appendix F.3 (24 December 2026, PDF p. 109, lines 6309–6318) uses the
simplicity of the projected orbit. Only a Lipschitz bound on the compact
orbit is needed here, and the original period need not be least.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL

/-- A nonconstant periodic integral curve of a locally Lipschitz autonomous
field has nowhere zero velocity and a positive period with no earlier
return at any phase. -/
theorem periodic_solution_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} {γ : ℝ → E} {T : ℝ}
    (hF : LocallyLipschitzOn D F) (hγ : ∀ t, γ t ∈ D)
    (hsol : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hT : 0 < T) (hper : Function.Periodic γ T) (hne : ∃ t s, γ t ≠ γ s) :
    (∀ t, F (γ t) ≠ 0) ∧ ∃ P : ℝ, 0 < P ∧ Function.Periodic γ P ∧
      ∀ t h : ℝ, h ∈ Ioo 0 P → γ (t + h) ≠ γ t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hsol t).continuousAt
  obtain ⟨_, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hper.compact_of_continuous hT.ne' hc) (hF.mono (range_subset_iff.mpr hγ))
  have agree {η : ℝ → E} {a : ℝ} (hd : ∀ t, HasDerivAt η (F (η t)) t)
      (hm : ∀ t, η t ∈ range γ) (he : η a = γ a) : η = γ :=
    ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => range γ) (fun _ => hL)
      (fun t => ⟨hd t, hm t⟩) (fun t => ⟨hsol t, mem_range_self t⟩) he
  have hv (t) : F (γ t) ≠ 0 := by
    intro ht
    have he : (fun _ => γ t) = γ := agree (a := t)
      (fun s => by rw [ht]; exact hasDerivAt_const s _) (fun _ => mem_range_self t) rfl
    obtain ⟨a, b, hab⟩ := hne
    exact hab ((congrFun he a).symm.trans (congrFun he b))
  have period {a h : ℝ} (he : γ (a + h) = γ a) : Function.Periodic γ h := by
    have eq : (fun t => γ (t + h)) = γ := agree (a := a)
      (fun t => (hsol (t + h)).comp_add_const t h) (fun t => mem_range_self (t + h)) he
    exact fun t => congrFun eq t
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ h ≠ γ 0 :=
    ((hsol 0).eventually_ne (hv 0)).filter_mono (nhdsGT_le_nhdsNE 0)
  obtain ⟨δ, hδ, hno⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  have lb {h : ℝ} (hh : 0 < h) (h0 : γ h = γ 0) : δ ≤ h :=
    le_of_not_gt fun hlt => hno ⟨hh, hlt⟩ h0
  let R := Ici δ ∩ {h | γ h = γ 0}
  have hclosed : IsClosed R := isClosed_Ici.inter (isClosed_eq hc continuous_const)
  have hleast := hclosed.isLeast_csInf ⟨T, lb hT hper.eq, hper.eq⟩
    ⟨δ, fun _ hh => hh.1⟩
  have hP : Function.Periodic γ (sInf R) :=
    period (a := 0) (by rw [zero_add]; exact hleast.1.2)
  refine ⟨hv, sInf R, lt_of_lt_of_le hδ hleast.1.1, hP, ?_⟩
  intro t h hh he
  have h0 := (period he).eq
  exact hh.2.not_ge (hleast.2 ⟨lb hh.1 h0, h0⟩)

end CQL
