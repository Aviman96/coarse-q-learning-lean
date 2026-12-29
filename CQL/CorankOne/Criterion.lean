module

public import CQL.CorankOne.Perturbation
public import CQL.FoldIndex.Families

/-! # Persistence in one transverse family forces a unit local degree -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter Function Metric Module CQL.Orientation Degree
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {H B : Space ι → Space ι} {p : Space ι}

theorem unit_regular (h : Admissible H) (hz : H p = 0)
    (hi : Injective (fderiv ℝ H p)) : index H p = 1 ∨ index H p = -1 := by
  have hn : jac H p ≠ 0 := by
    change LinearMap.det (fderiv ℝ H p).toLinearMap ≠ 0
    rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
    exact hi
  rw [index_regular h hz hn,orientation]
  split <;> simp

theorem unit_of_persistence (h : Admissible H) (k : ContDiff ℝ ∞ B) (hz : H p = 0)
    (hd : finrank ℝ (LinearMap.ker (fderiv ℝ H p).toLinearMap) ≤ 1)
    (hb : B p ∉ LinearMap.range (fderiv ℝ H p).toLinearMap)
    (hi : ∀ᶠ y in 𝓝 p, H y = 0 → y = p)
    (hp : FoldIndex.Persists (family H B) (p,0)) :
    index H p = 1 ∨ index H p = -1 := by
  obtain ⟨u,hu⟩ := coordinate hd
  obtain ⟨c,hc,hs⟩ := separating_tilt h.smooth k hz hu hb hi hp
  obtain ⟨G,hG,_,he,hi'⟩ := IndexSymmetry.replace_local h
    (tilt_smooth h.smooth k) hz (tilt_zero hz) hs
  rw [hi']
  apply unit_regular hG (he.self_of_nhds.trans (tilt_zero hz))
  rw [he.fderiv_eq]
  exact tilt_regular h.smooth k hu hb hc

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
    {β : Sensitivity} {v : Valuation S}

def corank (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : ℕ :=
  finrank ℝ (LinearMap.ker (fderiv ℝ (Regularity.residual T β) v).toLinearMap)

theorem criterion (hv : IsSVE T β v) (hd : corank T β v ≤ 1)
    (h : ∀ b : Valuation S, b ∉ LinearMap.range
      (fderiv ℝ (Regularity.residual T β) v).toLinearMap →
      ∃ B : Valuation S → Valuation S, ContDiff ℝ ∞ B ∧
        B v ∉ LinearMap.range (fderiv ℝ (Regularity.residual T β) v).toLinearMap ∧
        FoldIndex.Persists (family (Regularity.residual T β) B) (v,0)) :
    equilibriumIndex T β v = 1 ∨ equilibriumIndex T β v = -1 := by
  have hz : Regularity.residual T β v = 0 := sub_eq_zero.mpr hv
  by_cases hi : Injective (fderiv ℝ (Regularity.residual T β) v)
  · exact unit_regular (admissible T β) hz hi
  obtain ⟨b,hb⟩ := outside hi
  obtain ⟨B,hk,ht,hp⟩ := h b hb
  obtain ⟨r,hr,he⟩ := isolated_ball (Degree.finite T β) v
  apply unit_of_persistence (admissible T β) hk hz hd ht _ hp
  filter_upwards [closedBall_mem_nhds v hr] with x hx
  exact he x hx

end CQL.CorankOne
