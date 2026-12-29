module

public import CQL.Math.ExtendPeriod
public import CQL.Math.CompactPathLimits
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Returns, periodic continuations and connected limit sets

Elementary implications used for the planar classification in E.5.
A repetition on the forward ray determines the entire omega-limit.
A solution meeting a complete periodic orbit agrees with a time
translate on both sides of any interior meeting time.
-/

@[expose] public section

noncomputable section

open Set Filter CQL.Persistence
open scoped Topology

namespace CQL.PlanarLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {K : Set E} {γ η : ℝ → E}

theorem return_limit (hf : ContDiff ℝ 1 F) (hK : IsCompact K) (hγ : Solution K F γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (he : γ b = γ a) :
    ∃ η : ℝ → E, ∃ T > (0 : ℝ), (∀ t, HasDerivAt η (F (η t)) t) ∧
      Function.Periodic η T ∧ realTimeLimits γ = range η := by
  let T := b - a
  have hp : 0 < T := sub_pos.mpr hab
  obtain ⟨η,hd,hper,heq⟩ := PlanarReturn.periodic_of_return (F := F)
    hK hf (hγ.shift ha) hp (by simpa [T] using he) (fun _ _ => rfl)
  have hc : Continuous η := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hr := hper.compact_of_continuous hp.ne' hc
  refine ⟨η,T,hp,hd,hper,Subset.antisymm ?_ ?_⟩
  · apply realTimeLimits_subset hr.isClosed
    filter_upwards [eventually_ge_atTop a] with t ht
    exact ⟨t-a,by simpa using heq (show t-a ∈ Ici 0 from sub_nonneg.mpr ht)⟩
  · rintro _ ⟨t,rfl⟩
    have hu : Tendsto (fun n : ℕ => t + n*T) atTop atTop :=
      tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
    refine ⟨_,tendsto_atTop_add_const_right _ a hu, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hu.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    exact (hper.nat_mul n t).symm.trans (heq hn)

theorem nonconstant_of_regular (hd : ∀ t, HasDerivAt η (F (η t)) t)
    (hn : ∀ p ∈ range η, F p ≠ 0) : ∃ t s, η t ≠ η s := by
  by_contra! h
  have he : η = fun _ => η 0 := funext fun _ => h _ 0
  have hc : HasDerivAt η 0 0 := by rw [he]; exact hasDerivAt_const _ _
  exact hn _ (mem_range_self 0) ((hd 0).unique hc)

/-- The window centered at time one permits a crossing on either side. -/
theorem mem_orbit_of_hit (hf : ContDiff ℝ 1 F) (hK : IsCompact K)
    (hγ : Solution K F γ) (hd : ∀ t, HasDerivAt η (F (η t)) t)
    (hm : range η ⊆ K) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) (he : γ t ∈ range η) :
    γ 1 ∈ range η := by
  obtain ⟨s,hs⟩ := he
  let z (x : ℝ) := η (x + (s-t))
  have hz (x : ℝ) : HasDerivAt z (F (z x)) x :=
    (hd (x+(s-t))).comp_add_const x (s-t)
  have hh : γ t = z t := by simpa [z,show t + (s-t) = s by abel] using hs.symm
  obtain ⟨C,hC⟩ := lipschitz hK (F := F) (fun _ _ => hf.contDiffAt)
  have h : EqOn γ z (Icc 0 2) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => K)
      (fun _ _ => hC) ht (hγ.curve.continuousOn.mono Icc_subset_Ici_self)
      (fun x hx => (hγ.curve x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
      (fun _ hx => hγ.mem hx.1.le)
      (fun x _ => (hz x).continuousAt.continuousWithinAt) (fun x _ => hz x)
      (fun x _ => hm (mem_range_self _)) hh
  exact ⟨1 + (s-t), (h (show (1:ℝ) ∈ Icc 0 2 by constructor <;> norm_num)).symm⟩

omit [NormedSpace ℝ E] in
theorem connected_eq_orbit (hc : IsConnected K) (hr : IsClosed (range η))
    (hm : range η ⊆ K)
    (ho : ∀ p ∈ range η, ∃ U ∈ 𝓝 p, ∀ q ∈ K, q ∈ U → q ∈ range η) :
    K = range η := by
  let U := interior (Kᶜ ∪ range η)
  have hU : range η ⊆ U := by
    intro p hp
    obtain ⟨V,hV,hsub⟩ := ho p hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hV] with q hq
    by_cases h : q ∈ K
    · exact .inr (hsub q h hq)
    · exact .inl h
  have hsub {q} (hq : q ∈ K) (h : q ∈ U) : q ∈ range η :=
    (interior_subset h : q ∈ Kᶜ ∪ range η).resolve_left (fun hn => hn hq)
  have hcov : K ⊆ U ∪ (range η)ᶜ := by
    intro q _
    by_cases h : q ∈ range η
    · exact .inl (hU h)
    · exact .inr h
  have hdis : K ∩ (U ∩ (range η)ᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h.2.2 (hsub h.1 h.2.1)
  rcases isPreconnected_iff_subset_of_disjoint.mp hc.2 U (range η)ᶜ
    isOpen_interior hr.isOpen_compl hcov hdis with h | h
  · exact Subset.antisymm (fun _ hq => hsub hq (h hq)) hm
  · exact (h (hm (mem_range_self 0)) (mem_range_self 0)).elim

end CQL.PlanarLimit
