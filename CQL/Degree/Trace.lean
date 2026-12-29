module

public import CQL.Degree.Persistence
public import CQL.Degree.Slices
public import CQL.Equilibrium.Elementary
import Mathlib.Topology.Separation.Hausdorff

/-!
# Comparing a possibly singular fiber to nearby regular fibers

A locally constant label on the equilibrium graph can select a component.
The proof first isolates all roots. Nearby regular levels have no additional
roots outside the union, even if a particular slice has become empty.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open Set Filter Metric CQL.Orientation Regularity Regularity.Continuation
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (C : Sensitivity → Set (Valuation S))

def Label : Prop := ∀ β x, IsSVE T β x → ∀ᶠ z : Sensitivity × Valuation S in 𝓝 (β,x),
  IsSVE T z.1 z.2 → (z.2 ∈ C z.1 ↔ x ∈ C β)

def indexSum (β : Sensitivity) : ℤ :=
  ∑ p ∈ (Direct.finite_all_fibers T β).toFinset,
    if p ∈ C β then equilibriumIndex T β p else 0

theorem regular_trace {β : Sensitivity} (h : Regular T β) :
    indexSum T C β = tally (Regularity.residual T β) (C β) := by
  have hg : Good (Regularity.residual T β) :=
    ⟨residual_smooth _ _,residual_bound _ _,nonsingular_residual _ _ h⟩
  rw [tally_regular hg,indexSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp [zeros_residual]

theorem near_certificate (β : Sensitivity) (p : Valuation S) {r : ℝ} (hr : 0 < r)
    (hu : Alone (Regularity.residual T β) p r) :
    ∀ᶠ γ in 𝓝 β, Regular T γ →
      tally (Regularity.residual T γ) (ball p r) = equilibriumIndex T β p := by
  obtain ⟨ε,hε,he⟩ := index_certificate (admissible T β) hr hu
  have hf : Continuous (Function.uncurry (Regularity.residual T)) := by
    have hc : Continuous (fun z : Sensitivity × Valuation S =>
        (((T.parameters,z.1),z.2) : Point T.support × Valuation S)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact public_continuity.comp hc
  filter_upwards [family_close hf β p r hε] with γ hγ
  exact fun hg => he ⟨residual_smooth _ _,residual_bound _ _,nonsingular_residual _ _ hg⟩ hγ

variable {T C}

theorem Label.window (h : Label T C) (β : Sensitivity) (p : Valuation S) (hp : IsSVE T β p)
    {U : Set (Valuation S)} (hu : U ∈ 𝓝 p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∀ᶠ γ in 𝓝 β, Regular T γ →
      tally (Regularity.residual T γ) V = equilibriumIndex T β p ∧
        ∀ x ∈ zeros (Regularity.residual T γ), x ∈ V → (x ∈ C γ ↔ p ∈ C β) := by
  obtain ⟨W,hW,B,hB,hWB⟩ := mem_nhds_prod_iff.mp (h β p hp)
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hB)
  obtain ⟨b,hb,hb'⟩ := isolated_ball (finite T β) p
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have hs : ball p r ⊆ U ∩ B := (ball_subset_ball (min_le_left a b)).trans ha'
  refine ⟨ball p r,hs.trans inter_subset_left,isOpen_ball,mem_ball_self hr,?_⟩
  filter_upwards [hW,near_certificate T β p hr (hb'.mono (min_le_right a b))] with γ hγ hc
  refine fun hg => ⟨hc hg,fun x hx hv => ?_⟩
  rw [zeros_residual] at hx
  exact hWB (show (γ,x) ∈ W ×ˢ B from ⟨hγ,(hs hv).2⟩) hx

theorem Label.nearby (h : Label T C) (β : Sensitivity) :
    ∀ᶠ γ in 𝓝 β, Regular T γ → indexSum T C γ = indexSum T C β := by
  have hf := Direct.finite_all_fibers T β
  let s := hf.toFinset
  have hs (x) : x ∈ s ↔ IsSVE T β x := hf.mem_toFinset
  obtain ⟨U,hu,hd⟩ := hf.t2_separation
  choose! V hv ho hp he using fun p (h₁ : p ∈ s) =>
    h.window β p ((hs p).mp h₁) ((hu p).2.mem_nhds (hu p).1)
  have hc : sveSet T β ⊆ ⋃ p ∈ s, V p := by
    intro x hx
    have hi := (hs x).mpr hx
    exact mem_iUnion₂.mpr ⟨x,hi,hp x hi⟩
  have hh := (upperHemicontinuous_sveSet T).forall_isOpen β _
    (isOpen_biUnion (fun p h₁ => ho p h₁)) hc
  filter_upwards [hh,(eventually_all_finset s).mpr he] with γ hγ h'
  intro hg
  rw [regular_trace T C hg,tally_slices (finite T γ) (C γ) s V (fun p => p ∈ C β)]
  · refine Finset.sum_congr rfl fun p hi => ?_
    rw [(h' p hi hg).1]
  · intro x hx
    rw [zeros_residual] at hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hγ hx)
    exact ⟨i,Finset.mem_coe.mp hi,hx'⟩
  · intro p hi q hj hn
    exact (hd ((hs p).mp hi) ((hs q).mp hj) hn).mono (hv p hi) (hv q hj)
  · exact fun p hi => (h' p hi hg).2

end CQL.Degree
