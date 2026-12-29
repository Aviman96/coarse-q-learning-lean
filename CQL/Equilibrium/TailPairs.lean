module

public import CQL.Equilibrium.HighSensitivity
public import Mathlib.Order.Filter.Finite

/-!
# From coordinate limits to the full set of limiting valuations

The actual joint compactness and VE theorem selects the candidate pair
on one subsequence. Coordinate limits force convergence along the full
tail. A finite list of convergent exhaustive tails determines the exact
limiting set, even when two branches have identical limits.
-/

@[expose] public section
noncomputable section
namespace CQL.Tail
open Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def Converges (v : Sensitivity → Valuation S) (x : Valuation S)
    (q : ChoiceProfile T.support) : Prop :=
  Tendsto v atTop (𝓝 x) ∧
  Tendsto (fun β => logitProfile T.support β (v β)) atTop (𝓝 q) ∧
  IsLSVE T x ∧ IsVE T x q

theorem pair_limit {v : Sensitivity → Valuation S} (hv : ∀ᶠ β in atTop, IsSVE T β (v β))
    (hl : ∀ i, ∃ l : ℝ, Tendsto (fun β => v β i) atTop (𝓝 l))
    (hp : ∀ (ω : Menu T.support) (i : S), ∃ l : ℝ,
      Tendsto (fun β => logit β (v β) ω.val i) atTop (𝓝 l)) :
    ∃ x q, Converges T v x q := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hv
  let b := fun n : ℕ => B + (n : Sensitivity)
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : Sensitivity) ≤ b n from
      le_add_of_nonneg_left (show 0 ≤ B from bot_le)) tendsto_natCast_atTop_atTop
  obtain ⟨φ,x,q,hφ,hx,hq,hls,hve⟩ := exists_subseq_isLSVE_isVE T (u := v ∘ b) hb
    (fun n => hB (b n) (le_add_of_nonneg_right (show (0:Sensitivity) ≤ n from bot_le)))
  have ht := hb.comp hφ.tendsto_atTop
  refine ⟨x,q,tendsto_pi_nhds.mpr ?_,tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr ?_),hls,hve⟩
  · intro i
    obtain ⟨l,h⟩ := hl i
    have e : l = x i := tendsto_nhds_unique (h.comp ht) (tendsto_pi_nhds.mp hx i)
    exact e ▸ h
  · intro ω
    refine tendsto_pi_nhds.mpr ?_
    intro i
    obtain ⟨l,h⟩ := hp ω i
    have he := ((continuous_choiceProfile_entry ω i).tendsto q).comp hq
    have e : l = q.val ω i := tendsto_nhds_unique (h.comp ht) he
    exact e ▸ h

theorem limiting_set {I : Type*} [Finite I] {v : I → Sensitivity → Valuation S}
    {x : I → Valuation S} {q : I → ChoiceProfile T.support}
    (hex : ∀ᶠ β in atTop, range (fun i => v i β) = sveSet T β)
    (h : ∀ i, Converges T (v i) (x i) (q i)) :
    lsveSet T = range x ∧ (lsveSet T).Finite := by
  have eq : lsveSet T = range x := by
    ext y
    constructor
    · rintro ⟨b,u,hb,hs,hu⟩
      have f : ∀ᶠ n in atTop, ∃ i, v i (b n) = u n := by
        filter_upwards [hb.eventually hex] with n he
        exact (show u n ∈ range (fun i => v i (b n)) from he.symm ▸ hs n)
      obtain ⟨i,hi⟩ := frequently_exists.mp f.frequently
      exact ⟨i,tendsto_nhds_unique_of_frequently_eq ((h i).1.comp hb) hu hi⟩
    · rintro ⟨i,rfl⟩
      exact (h i).2.2.1
  exact ⟨eq,eq.symm ▸ finite_range x⟩

end CQL.Tail
