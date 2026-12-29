module

public import CQL.ValuationLimits.Triangle
public import CQL.Direct.HighBranches
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # A robust fully mixed continuum and finite limiting set on the same tree -/

@[expose] public section
noncomputable section
namespace CQL.ValuationLimits
open CyclicTriangle Set

theorem limits_finite {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S) :
    (lsveSet T).Finite := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := Direct.high_branches T
  exact hf

def mixed (T : ReducedTree (Fin 3)) : Set Mix :=
  {v | ∃ q, IsVE T v q ∧ ∀ (m : Menu T.support) (s : Fin 3), s ∈ m.val → 0 < q.val m s}

theorem mixed_subset (T : ReducedTree (Fin 3)) : mixed T ⊆ veSet T := by
  rintro v ⟨q,hq,_⟩
  exact ⟨q,hq⟩

/-- Countably many valuations, including all limits, cannot exhaust this interval. -/
theorem beyond_countable {T : ReducedTree (Fin 3)} {l r : ℝ} (hl : l < r)
    (h : ∀ t ∈ Ioo l r, FullyMixedDiagonalVE T t) (A : Set Mix) (ha : A.Countable) :
    ∃ t ∈ Ioo l r, (fun _ => t) ∈ mixed T \ (A ∪ lsveSet T) := by
  have hc := (ha.union (limits_finite T).countable).image (fun v => v 0)
  obtain ⟨t,ht,ht'⟩ := (hc.dense_compl ℝ).exists_between hl
  exact ⟨t,ht',h t ht',fun hm => ht ⟨_,hm,rfl⟩⟩

def contrast (T : ReducedTree (Fin 3)) : Prop :=
  ¬ (mixed T \ lsveSet T).Countable ∧ ¬ (veSet T).Countable ∧ (lsveSet T).Finite

theorem contrast_of_interval {T : ReducedTree (Fin 3)} {l r : ℝ} (hl : l < r)
    (h : ∀ t ∈ Ioo l r, FullyMixedDiagonalVE T t) : contrast T := by
  have hn : ¬ (mixed T \ lsveSet T).Countable := by
    intro hc
    obtain ⟨_,_,hp,hq⟩ := beyond_countable hl h _ hc
    exact hq (.inl ⟨hp,fun hm => hq (.inr hm)⟩)
  exact ⟨hn,fun hc => hn (hc.mono fun _ hv => mixed_subset _ hv.1),limits_finite _⟩

theorem robust_contrast {T : ReducedTree (Fin 3)} (hT : Symmetric T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0:ℝ) 1) :
    ∃ l r : ℝ, t₀ ∈ Ioo l r ∧ Ioo l r ⊆ Ioo (0:ℝ) 1 ∧
      ∃ U : Set (Parameters T.support), IsOpen U ∧ T.parameters ∈ U ∧
        ∀ θ ∈ U, (∀ t ∈ Ioo l r, FullyMixedDiagonalVE ⟨T.support, θ⟩ t) ∧
          contrast ⟨T.support, θ⟩ := by
  obtain ⟨l,r,ht,hs,U,ho,hm,hu⟩ := robust_fullyMixedDiagonalVE hT t₀ ht₀
  exact ⟨l,r,ht,hs,U,ho,hm,fun θ hθ =>
    ⟨hu θ hθ,contrast_of_interval (ht.1.trans ht.2) (hu θ hθ)⟩⟩

theorem generic_contrast {T : ReducedTree (Fin 3)} (hT : Symmetric T)
    {G : Set (Parameters T.support)} (hg : Dense G)
    {V : Set (Parameters T.support)} (ho : IsOpen V) (hv : T.parameters ∈ V) :
    ∃ θ ∈ G ∩ V, contrast ⟨T.support, θ⟩ := by
  obtain ⟨_,_,_,_,U,hu,hm,h⟩ := robust_contrast hT (1/2) (by constructor <;> norm_num)
  obtain ⟨θ,hθ,hin,hθu⟩ := hg.exists_mem_open (ho.inter hu) ⟨_,hv,hm⟩
  exact ⟨θ,⟨hθ,hin⟩,(h θ hθu).2⟩

end CQL.ValuationLimits
