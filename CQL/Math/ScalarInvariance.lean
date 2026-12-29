module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.OrderClosed

/-! Strict boundary signs on a continuous scalar path and the signs forced
by convergence of a path initialized at the boundary. Appendix C.4(ii). -/

@[expose] public section
open Set Filter
open scoped Topology
namespace CQL

/-- A scalar path cannot leave through an upper boundary where its velocity is strictly negative. -/
theorem scalar_upper_of_contact {u du : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (h0 : u 0 ≤ a) (hc : ∀ t ≥ 0, u t = a → du t < 0) :
    ∀ t ≥ 0, u t ≤ a := by
  intro t ht
  have cont : ContinuousOn u (Icc 0 t) := (HasDerivWithinAt.continuousOn hd).mono Icc_subset_Ici_self
  exact image_le_of_deriv_right_lt_deriv_boundary cont
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (B := fun _ => a) h0 (fun s => hasDerivAt_const s a)
    (fun s hs he => hc s hs.1 he) ⟨ht,le_rfl⟩

theorem scalar_lower_of_contact {u du : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (h0 : a ≤ u 0) (hc : ∀ t ≥ 0, u t = a → 0 < du t) :
    ∀ t ≥ 0, a ≤ u t := by
  intro t ht
  apply neg_le_neg_iff.mp
  exact scalar_upper_of_contact (u:= fun s => -u s) (du:=fun s => -du s)
    (fun s hs => (hd s hs).neg) (neg_le_neg h0) (fun s hs eq => neg_neg_of_pos (hc s hs (neg_inj.mp eq))) t ht

/-- Choose a solution starting at an arbitrary nonstationary level. If it
converges strictly above that level, its common velocity there is positive. -/
theorem scalar_positive_of_attraction {u du : ℝ → ℝ} {a l f : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (h0 : u 0 = a) (hc : ∀ t ≥ 0, u t = a → du t = f)
    (hlim : Tendsto u atTop (𝓝 l)) (ha : a < l) (hn : f ≠ 0) : 0 < f := by
  by_contra! h
  have hb := scalar_upper_of_contact hd h0.le fun t ht he => (hc t ht he).trans_lt (lt_of_le_of_ne h hn)
  exact ha.not_ge (le_of_tendsto hlim ((eventually_ge_atTop (0:ℝ)).mono hb))

theorem scalar_negative_of_attraction {u du : ℝ → ℝ} {a l f : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt u (du t) (Ici 0) t)
    (h0 : u 0 = a) (hc : ∀ t ≥ 0, u t = a → du t = f)
    (hlim : Tendsto u atTop (𝓝 l)) (ha : l < a) (hn : f ≠ 0) : f < 0 := by
  apply neg_pos.mp
  exact scalar_positive_of_attraction
    (u:=fun t => -u t) (du:=fun t => -du t) (fun t ht => (hd t ht).neg)
    (congrArg Neg.neg h0) (fun t ht he => congrArg Neg.neg (hc t ht (neg_inj.mp he))) hlim.neg
    (neg_lt_neg ha) (neg_ne_zero.mpr hn)
end CQL
