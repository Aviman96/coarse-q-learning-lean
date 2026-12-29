module

public import CQL.FoldIndex.Vertical
import Mathlib.Analysis.Analytic.Constructions

/-!
# An obstruction to persistence

Here the parameter ranges over an open interval of the real line.
The neighborhood of states is fixed before the alternative parameter is chosen.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H K : E × ℝ → E} {p : E × ℝ}
    {g : E × ℝ → E × ℝ} {x : ℝ → E × ℝ}

def Persists (K : E × ℝ → E) (p : E × ℝ) : Prop :=
  ∀ U ∈ 𝓝 p.1, ∀ᶠ t in 𝓝 p.2, ∃ y ∈ U, K (y,t) = 0

def Vacant (K : E × ℝ → E) (p : E × ℝ) (J : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 p, J * (y.2 - p.2) < 0 → K y ≠ 0

omit [NormedSpace ℝ E] in
theorem Vacant.removes {J : ℝ} (h : Vacant K p J) (hn : J ≠ 0) : ¬ Persists K p := by
  intro hc
  obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp
    (show {y | J * (y.2 - p.2) < 0 → K y ≠ 0} ∈ 𝓝 (p.1,p.2) from h)
  have ht : ∃ᶠ t in 𝓝 p.2, J * (t - p.2) < 0 := by
    rcases lt_or_gt_of_ne hn with hj|hj
    · exact (frequently_gt_nhds _).mono fun _ hl => mul_neg_of_neg_of_pos hj (sub_pos.mpr hl)
    · exact (frequently_lt_nhds _).mono fun _ hl => mul_neg_of_pos_of_neg hj (sub_neg.mpr hl)
  obtain ⟨t,ht,ht',u,hu',hz⟩ := (ht.and_eventually
    ((eventually_mem_set.mpr hv).and (hc _ hu))).exists
  exact he (show (u,t) ∈ U ×ˢ V from ⟨hu',ht'⟩) ht hz

theorem vacant [FiniteDimensional ℝ E] (c : IsCramerChart H p g x)
    (ha : AnalyticAt ℝ H p) (hd : stateDet H p = 0) :
    Vacant H p (foldJacobian H p) := by
  obtain ⟨U,hu,_,he⟩ := c.hasPair ha hd univ univ_mem
  have hf : ∀ᶠ y in 𝓝 p, y.1 ∈ U :=
    continuous_fst.continuousAt.eventually (eventually_mem_set.mpr hu)
  filter_upwards [hf,continuous_snd.continuousAt.eventually he] with y hy hb hn
  exact hb.1 hn y.1 hy

end CQL.FoldIndex
