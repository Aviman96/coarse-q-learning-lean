module

public import CQL.CycleCapture.Basin
import Mathlib.Tactic.Linarith

/-!
# Stopped tracking and the first potential exit

A short comparison begins at the entry date. After a long time,
the comparison begins at the last available window of the required
length. Both use only times strictly before the endpoint for trapping.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}
variable {K V : Set (Valuation S × Valuation S)} {p : Valuation S × Valuation S}

theorem Basin.trap (h : Basin T β K V) (hp : p ∈ K) (M : TimeMesh)
    (hM : Tendsto M.step atTop (𝓝 0)) :
    ∃ r > (0:ℝ), ∃ η > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z noise : ℕ → (Valuation S × Valuation S),
      (∀ j, z j ∈ jointStateDomain S) →
      (∀ j, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
        M.step j • sufficientDrift T β (jointToSufficient (z j)) + (noise (j+1) - noise j)) →
      dist (z n) p < r → (∀ l ≥ n, ‖noise l - noise n‖ ≤ η) →
      ∀ m ≥ n, z m ∈ V := by
  obtain ⟨ε,hε,htube⟩ := h.tube
  obtain ⟨b,hb,hb'⟩ := h.long (half_pos hε)
  obtain ⟨r,hr,hr'⟩ := h.short hp (half_pos hε) b
  obtain ⟨η,hη,N,hN⟩ := M.jointStoppedEulerTracking T β h.compact h.domain
    (show 0 ≤ b+1 by linarith) hM (half_pos hε)
  refine ⟨r,hr,η,hη,N,?_⟩
  intro n hn z noise hz hrec hstart hnoise
  obtain ⟨hstep,htrack⟩ := hN n hn
  obtain ⟨hnV,hshort⟩ := hr' _ (hz n) hstart
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases hm.eq_or_lt with rfl | hnm
    · exact hnV
    have step (k : ℕ) (hk : n ≤ k) (hkm : k < m)
        (ht : M.time m - M.time k ≤ b+1)
        (hx : ∃ q ∈ K, dist (jointToSufficient (jointFlow T β
          (M.time m - M.time k) (z k))) (jointToSufficient q) < ε/2) : z m ∈ V := by
      obtain ⟨q,hq,hw⟩ := hx
      have hh := htrack z noise hrec hnoise k hk m hkm.le ht (ih k hkm hk) (by
        intro j hj
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
        exact ih j hu (hk.trans hl))
      exact htube _ (hz m) _ hq ((dist_triangle _ _ _).trans_lt
        ((add_lt_add hh hw).trans_eq (add_halves ε)))
    rcases lt_or_ge (M.time m - M.time n) b with hs | hl
    · exact step n le_rfl hnm (by linarith) (hshort _
        ⟨sub_nonneg.mpr (M.strict.monotone hnm.le),hs.le⟩)
    · obtain ⟨k,hk,hkm,ht⟩ := M.exists_preceding_window hb hstep hl
      exact step k hk hkm ht.2 (hb' _ ht.1 _ (ih k hkm hk))

end CQL.Capture
