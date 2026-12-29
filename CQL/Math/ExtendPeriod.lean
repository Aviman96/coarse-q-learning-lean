module

public import CQL.Math.CompactSemiflow
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! A forward solution returning to its initial point extends to the
entire real axis. The equation holds at the joins as well. -/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Filter CQL.Persistence
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : E → E} {u : ℝ → E} {T : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem extend_period (hT : 0 < T) (h : ∀ t ≥ 0, u (t+T) = u t) :
    ∃ z : ℝ → E, Function.Periodic z T ∧ EqOn z u (Ici 0) ∧ range z ⊆ u '' Ico 0 T := by
  let z (x : ℝ) := u (toIcoMod hT 0 x)
  refine ⟨z,fun x => congrArg u (toIcoMod_add_right hT 0 x),?_,?_⟩
  · have step (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : u (x+n • T) = u x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,← add_assoc,h _ (add_nonneg hx (nsmul_nonneg hT.le n)),ih]
    intro t ht
    let n := ⌊t/T⌋₊
    have hu : t - n • T ∈ Ico 0 (0+T) := by
      rw [mem_Ico, zero_add,nsmul_eq_mul]
      exact ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))),
        by have hn : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
           linarith⟩
    change u (toIcoMod hT 0 t) = u t
    rw [← toIcoMod_sub_nsmul hT 0 t n,(toIcoMod_eq_self hT).mpr hu]
    simpa only [sub_add_cancel] using (step _ hu.1 n).symm
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,toIcoMod_mem_Ico' hT t,rfl⟩

/-- Only the segment between returns must solve the unmodified equation.
The autonomous auxiliary field supplies uniqueness at the joins. -/
theorem periodic_of_return {D : Set E} (hD : IsCompact D) (hg : ContDiff ℝ 1 G)
    (hu : Solution D G u) (hT : 0 < T) (he : u T = u 0)
    (hmatch : ∀ t ∈ Icc 0 T, G (u t) = F (u t)) :
    ∃ z : ℝ → E, (∀ t, HasDerivAt z (F (z t)) t) ∧ Function.Periodic z T ∧ EqOn z u (Ici 0) := by
  have hr : EqOn (fun t => u (t+T)) u (Ici 0) :=
    (hu.shift hT.le).unique hu hD (fun _ _ => hg.contDiffAt) (by simp [he])
  obtain ⟨z,hp,hz,hs⟩ := extend_period hT (fun t ht => hr ht)
  refine ⟨z,?_,hp,hz⟩
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
  have ht : 0 < t+n • T := by
    rw [nsmul_eq_mul]
    linarith [(div_lt_iff₀ hT).mp hn]
  have hs' : (fun r : ℝ => u (r+n • T)) =ᶠ[𝓝 t] z := by
    have ha : ContinuousAt (fun r : ℝ => r+n • T) t := by fun_prop
    filter_upwards [ha (lt_mem_nhds ht)] with r h
    exact (hz (show r+n • T ∈ Ici (0:ℝ) from le_of_lt h)).symm.trans (by simpa only [nsmul_eq_mul] using hp.nat_mul n r)
  have hd := ((hu.curve _ ht.le).hasDerivAt (Ici_mem_nhds ht)).comp_add_const t (n • T)
  obtain ⟨s,hsl,hsu⟩ := hs (mem_range_self t)
  rw [← show G (z t) = F (z t) by rw [← hsu]; exact hmatch s (Ico_subset_Icc_self hsl),
    ← hs'.eq_of_nhds]
  exact hd.congr_of_eventuallyEq hs'.symm

end CQL.PlanarReturn
