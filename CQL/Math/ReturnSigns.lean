module

public import CQL.Math.LinearTurn
public import CQL.Math.UniformGraph

/-! Compact control of radial drift and the signs at the two ends of
the angular window. The parameter need only vary continuously at zero. -/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Filter
open scoped Topology

/-- Conditions along the family of arcs needed for the return test. -/
def Sides (a b c d R : ℝ) (L : Plane → ℝ) (u : Plane → Plane) : Prop :=
  ∀ p ∈ Icc (a,0) (b,d),
    ‖u p‖ < R ∧
    (c ≤ p.2 → 0 < (u p).1) ∧
    (p.2 = c → (u p).2 < 0) ∧
    (p.2 = d → 0 < (u p).2) ∧
    (p.1 = a → L (u p) < 0) ∧
    (p.1 = b → 0 < L (u p))

theorem sign_transfer {a b c d R ω : ℝ} (ha : 0 < a) (hb : b < R)
    (hc : ∀ r > (0:ℝ), (turn ω r c).2 < 0)
    (hd : ∀ r > (0:ℝ), 0 < (turn ω r d).2)
    (hr : ∀ r > (0:ℝ), ∀ t ∈ Icc c d, 0 < (turn ω r t).1)
    {L : ℝ → Plane → ℝ} (hl : ∀ x, ContinuousAt (fun p : Plane × ℝ => L p.2 p.1) (x,0))
    (h₁ : ∀ x, sqrad x = a^2 → L 0 x < 0)
    (h₂ : ∀ x, sqrad x = b^2 → 0 < L 0 x)
    {u : ℝ → Plane → Plane}
    (hu : ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ), ∀ p ∈ Icc (a,0) (b,d),
      dist (u s p) (turn ω p.1 p.2) < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), Sides a b c d R (L s) (u s) := by
  let g (p : Plane) := turn ω p.1 p.2
  let P (p : Plane) (s : ℝ) (z : Plane) : Prop :=
    ‖z‖ < R ∧ (c ≤ p.2 → 0 < z.1) ∧
    (p.2 = c → z.2 < 0) ∧ (p.2 = d → 0 < z.2) ∧
    (p.1 = a → L s z < 0) ∧ (p.1 = b → 0 < L s z)
  refine graph_test (K := Icc (a,0) (b,d)) (f := u) (g := g)
    (P := P) isCompact_Icc (by unfold g turn; fun_prop) hu ?_
  rintro ⟨r,t⟩ h
  have hp := ha.trans_le h.1.1
  let z := turn ω r t
  let q := ((r,t), (0:ℝ), z)
  have hn : ‖z‖ < R := (turn_le hp.le ω t).trans_lt (h.2.1.trans_lt hb)
  rw [← nhds_prod_eq,← nhds_prod_eq]
  have hnorm : ∀ᶠ p : Plane × ℝ × Plane in 𝓝 q, ‖p.2.2‖ < R :=
    (continuous_snd.snd.norm.continuousAt).eventually (gt_mem_nhds hn)
  have hright : ∀ᶠ p : Plane × ℝ × Plane in 𝓝 q, c ≤ p.1.2 → 0 < p.2.2.1 := by
    by_cases hm : c ≤ t
    · have hpos : 0 < z.1 := hr r hp t ⟨hm,h.2.2⟩
      exact ((continuous_snd.snd.fst.continuousAt).eventually
        (lt_mem_nhds hpos)).mono fun _ hz _ => hz
    · filter_upwards [continuous_fst.snd.continuousAt (gt_mem_nhds (lt_of_not_ge hm))] with p ht ht'
      exact (not_le_of_gt ht ht').elim
  have hlo : ∀ᶠ p : Plane × ℝ × Plane in 𝓝 q, p.1.2 = c → p.2.2.2 < 0 := by
    by_cases hm : t = c
    · have hneg : z.2 < 0 := by rw [show z = turn ω r c by rw [← hm]]; exact hc r hp
      exact ((continuous_snd.snd.snd.continuousAt).eventually
        (gt_mem_nhds hneg)).mono fun _ hz _ => hz
    · filter_upwards [continuous_fst.snd.continuousAt (compl_singleton_mem_nhds hm)] with p ht ht'
      exact (ht ht').elim
  have hhi : ∀ᶠ p : Plane × ℝ × Plane in 𝓝 q, p.1.2 = d → 0 < p.2.2.2 := by
    by_cases hm : t = d
    · have hpos : 0 < z.2 := by rw [show z = turn ω r d by rw [← hm]]; exact hd r hp
      exact ((continuous_snd.snd.snd.continuousAt).eventually
        (lt_mem_nhds hpos)).mono fun _ hz _ => hz
    · filter_upwards [continuous_fst.snd.continuousAt (compl_singleton_mem_nhds hm)] with p ht ht'
      exact (ht ht').elim
  have hv : ContinuousAt (fun p : Plane × ℝ × Plane => L p.2.1 p.2.2) q :=
    (hl z).comp (x := q) (f := fun p : Plane × ℝ × Plane => (p.2.2,p.2.1))
      (by fun_prop)
  have hm : ∀ᶠ p : Plane × ℝ × Plane in 𝓝 q, p.1.1 = a → L p.2.1 p.2.2 < 0 := by
    by_cases he : r = a
    · exact (hv.eventually (gt_mem_nhds (h₁ z (by simp [z,he])))).mono fun _ hy _ => hy
    · filter_upwards [continuous_fst.fst.continuousAt (compl_singleton_mem_nhds he)] with p ht ht'
      exact (ht ht').elim
  have hM : ∀ᶠ p : Plane × ℝ × Plane in 𝓝 q, p.1.1 = b → 0 < L p.2.1 p.2.2 := by
    by_cases he : r = b
    · exact (hv.eventually (lt_mem_nhds (h₂ z (by simp [z,he])))).mono fun _ hy _ => hy
    · filter_upwards [continuous_fst.fst.continuousAt (compl_singleton_mem_nhds he)] with p ht ht'
      exact (ht ht').elim
  exact hnorm.and (hright.and (hlo.and (hhi.and (hm.and hM))))

end CQL.PlanarReturn
