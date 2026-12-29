module

public import CQL.PlanarChains.Into

/-!
# Long signed trajectories enter a smaller bounded tube

A positive lower bound for each step prevents infinitely many
steps in a finite time. Uniqueness and actual concatenation allow
the residual time to be measured from the new section point.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}
variable {S : Section D F γ}
namespace Side
variable (L : Side S)

def tube (a M : ℝ) : Set Plane :=
  {z | ∃ r ∈ Icc 0 a, ∃ t ∈ Icc (-M) M, Reaches D F (L.line r) t z}

variable {a b M : ℝ} {L : Side S}

theorem Step.enters (h : L.Step a b σ) (hF : AnalyticOnNhd ℝ F D)
    {r : ℝ} (hr : r ∈ Icc 0 a) (ht : L.cap ≤ σ*t)
    (hy : Reaches D F (L.line r) t y) : y ∈ L.tube b L.cap := by
  have hc := L.cap_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (σ*t / (L.cap/4))
  have hb := (div_lt_iff₀ (by positivity : 0 < L.cap/4)).mp hn
  have hp := hc.le.trans ht
  have hi : r ≤ b ∨ L.cap ≤ σ*t := Or.inr ht
  clear ht hn
  induction n generalizing r t with
  | zero => simp only [Nat.cast_zero,zero_mul] at hb; exact (hp.not_gt hb).elim
  | succ n ih =>
    by_cases hlt : σ*t < L.cap
    · refine ⟨r,⟨hr.1,hi.resolve_right hlt.not_ge⟩,t,?_,hy⟩
      rcases h.sign with hs | hs <;> rw [hs] at hp hlt <;> constructor <;> linarith
    obtain ⟨q,hq,s,hs,hstep⟩ := h.reach r hr
    have ind : σ * (t - σ*s) = σ*t - s := by
      rcases h.sign with hh | hh <;> rw [hh] <;> ring
    have hq' := (backwards hstep).add hF hy
    rw [show -(σ*s)+t = t-σ*s by ring] at hq'
    apply ih (r := q) (t := t-σ*s) ⟨hq.1,hq.2.trans h.smaller.le⟩ hq'
    · rw [ind]
      rw [Nat.cast_succ] at hb
      linarith [hs.1]
    · rw [ind]
      exact sub_nonneg.mpr (hs.2.trans (le_of_not_gt hlt))
    · exact Or.inl hq.2

theorem Step.long (h : L.Step a b σ) (hF : AnalyticOnNhd ℝ F D)
    (hm : L.cap ≤ M) (hx : x ∈ L.tube a M) (ht : 2*M ≤ σ*t)
    (hy : Reaches D F x t y) : y ∈ L.tube b L.cap := by
  obtain ⟨r,hr,s,hs,hh⟩ := hx
  apply h.enters hF hr _ (hh.add hF hy)
  rw [mul_add]
  have hl : -M ≤ σ*s := by
    rcases h.sign with he | he <;> rw [he] <;> linarith [hs.1,hs.2]
  linarith

end Side
end CQL.PlanarChains
