module

public import CQL.Dynamics.HighSingleton
public import CQL.Equilibrium.HighSingletonLimits

/-! Compactness and the verified finite-sensitivity uniqueness supply actual
joint high-shift SVE clusters at arbitrarily large sensitivities. -/
@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def branch (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z) (β : Sensitivity) : Valuation S :=
  (globalStability T h hz β).choose

theorem isSVE_iff_branch (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z) (β : Sensitivity) (u : Valuation S) :
    IsSVE (shift T z) β u ↔ u = branch T h hz β :=
  ⟨(globalStability T h hz β).choose_spec.2.1 u, fun he => he ▸ (globalStability T h hz β).choose_spec.1⟩

theorem exists_mixed_subsequence (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z)
    {b : ℕ → Sensitivity} (hb : Tendsto b atTop atTop) :
    ∃ (φ : ℕ → ℕ) (v : Valuation S) (q : ChoiceProfile T.support), StrictMono φ ∧
      Tendsto (fun n => branch T h hz (b (φ n))) atTop (𝓝 v) ∧
      Tendsto (fun n => logitProfile T.support (b (φ n)) (branch T h hz (b (φ n)))) atTop (𝓝 q) ∧
      IsVE (shift T z) v q ∧ Mixes q := by
  have hs (n : ℕ) := (isSVE_iff_branch T h hz (b n) _).2 rfl
  obtain ⟨φ,v,q,hφ,hv,hq,_,hVE⟩ := exists_subseq_isLSVE_isVE (shift T z) hb hs
  have hm := (cluster_mixes T h hz (hb.comp hφ.tendsto_atTop) (fun n => hs (φ n)) hv hq).2
  exact ⟨φ,v,q,hφ,hv,hq,hVE,hm⟩

end CQL.HighSingleton
