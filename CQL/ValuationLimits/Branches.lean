module

public import CQL.Structure.Fixed
public import CQL.Direct.HighBranches
public import CQL.ValuationLimits.Choice
public import CQL.Equilibrium.IntervalComponents

/-! # The finite set of limiting valuation and choice pairs -/

@[expose] public section
noncomputable section
namespace CQL.ValuationLimits
open Set Filter Tail
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def limitingPairs : Set (Valuation S × ChoiceProfile T.support) :=
  {z | ∃ (β : ℕ → Sensitivity) (v : ℕ → Valuation S),
    Tendsto β atTop atTop ∧ (∀ n, IsSVE T (β n) (v n)) ∧
    Tendsto v atTop (𝓝 z.1) ∧
    Tendsto (fun n => logitProfile T.support (β n) (v n)) atTop (𝓝 z.2)}

theorem exact_pairs {n : ℕ} {B : Sensitivity} {b : Fin n → ℝ → Valuation S}
    {x : Fin n → Valuation S} {q : Fin n → ChoiceProfile T.support}
    (hs : Sections T (Ioi (B : ℝ)) b)
    (hc : ∀ i, Converges T (fun β : Sensitivity => b i β) (x i) (q i)) :
    limitingPairs T = range (fun i => (x i,q i)) := by
  ext z
  constructor
  · rintro ⟨β,v,hβ,hv,hx,hq⟩
    have hf : ∀ᶠ n in atTop, ∃ i, b i (β n) = v n := by
      filter_upwards [hβ.eventually (Sections.exhaust_tail T hs)] with n he
      exact (show v n ∈ range (fun i => b i (β n)) from he.symm ▸ hv n)
    obtain ⟨i,hi⟩ := frequently_exists.mp hf.frequently
    refine ⟨i,Prod.ext ?_ ?_⟩
    · exact tendsto_nhds_unique_of_frequently_eq ((hc i).1.comp hβ) hx hi
    · apply tendsto_nhds_unique_of_frequently_eq ((hc i).2.1.comp hβ) hq
      exact hi.mono fun n he => congrArg (logitProfile T.support (β n)) he
  · rintro ⟨i,rfl⟩
    choose β hβ using fun n : ℕ => exists_gt (max B (n : Sensitivity))
    have ht : Tendsto β atTop atTop :=
      tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hβ n).le)
        tendsto_natCast_atTop_atTop
    refine ⟨β,fun n => b i (β n),ht,fun n => ?_,(hc i).1.comp ht,(hc i).2.1.comp ht⟩
    have hB : B < β n := (le_max_left _ _).trans_lt (hβ n)
    change b i (β n) ∈ sveSet T (β n)
    rw [← (hs.2 (β n) hB).2]
    exact ⟨i,rfl⟩

theorem projected_limits : Prod.fst '' limitingPairs T = lsveSet T := by
  obtain ⟨B,_,n,_,b,x,q,hs,hc,he,_⟩ := Direct.high_branches T
  rw [exact_pairs T hs hc,he]
  exact (Set.range_comp Prod.fst (fun i => (x i,q i))).symm

theorem finite_pairs : (limitingPairs T).Finite := by
  obtain ⟨B,_,n,_,b,x,q,hs,hc,_⟩ := Direct.high_branches T
  rw [exact_pairs T hs hc]
  exact finite_range _

theorem pair_conventions {z : Valuation S × ChoiceProfile T.support}
    (h : z ∈ limitingPairs T) :
    Greedy T.support z.1 z.2 ∧
    (∀ s, z.1 s * selectionMass T z.2 s = profileRewardMass T z.2 s) ∧
    (∀ s, 0 < selectionMass T z.2 s →
      z.1 s = profileRewardMass T z.2 s / selectionMass T z.2 s) ∧
    (∀ s, selectionMass T z.2 s = 0 →
      ∀ a : ℝ, a * selectionMass T z.2 s = profileRewardMass T z.2 s) := by
  obtain ⟨β,v,hβ,hv,hx,hq⟩ := h
  have he := isVE_of_tendsto_logitProfile T hβ hv hx hq
  exact ⟨he.1,he.2,((isVE_iff_greedy_and_positiveMass_consistency ..).mp he).2,
    fun s hz => balance_of_zero T z.2 s hz⟩

theorem connected_sheets (I : Set ℝ) (ho : IsOpen I) (hn : I.Nonempty)
    (hp : IsPreconnected I) (hi : I ⊆ Ioi 0 \ ExpTangent.exceptional T) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n → ℝ → Valuation S, Sections T I b ∧
      ∀ i t, t ∈ I →
        let G := {z : ℝ × Valuation S | z.1 ∈ I ∧ IsSVE T z.1.toNNReal z.2}
        let A := (fun x : ℝ => (x,b i x)) '' I
        IsPathConnected A ∧ connectedComponentIn G (t,b i t) = A ∧
          pathComponentIn G (t,b i t) = A := by
  obtain ⟨n,h,b,hs⟩ := (Direct.analytic_intervals T).2.2 I ho hn hp hi
  exact ⟨n,h,b,hs,fun i _ ht => Regularity.interval_branch_component T hp
    (fun _ hx => (hi hx).1) hs.1 hs.2 i ht⟩

theorem closest :
    (limitingPairs T).Finite ∧ (lsveSet T).Finite ∧ (lsveSet T).Nonempty ∧
    lsveSet T ⊆ veSet T ∧
    IsClosed {z : Valuation S × ChoiceProfile T.support | IsVE T z.1 z.2} ∧
    IsCompact (univ : Set (ChoiceProfile T.support)) ∧ IsClosed (veSet T) ∧
    Tendsto (fun β : Sensitivity => sSup ((fun v => Metric.infDist v (lsveSet T)) ''
      sveSet T β)) atTop (𝓝 0) := by
  have h := lsveSet_nonempty_isCompact_and_tendsto T
  have hf : (lsveSet T).Finite := projected_limits T ▸ (finite_pairs T).image Prod.fst
  exact ⟨finite_pairs T,hf,h.1,lsveSet_subset_veSet T,isClosed_vePairs T,isCompact_univ,
    isClosed_veSet T,h.2.2⟩

end CQL.ValuationLimits
