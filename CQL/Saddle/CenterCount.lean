module

public import CQL.Saddle.ThroughZero

/-!
# Determinant sign and the change in unstable dimension

The product of all complementary eigenvalues has real part of fixed
nonzero sign. Dividing the real determinant by this product therefore
determines the side of the imaginary axis of the distinguished root.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sign_factor {a b d : ℝ} (h : 0 < a*b) :
    0 < d*a ↔ 0 < d*b := by
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [mul_pos_iff_of_pos_right ha,mul_pos_iff_of_pos_right hb]
  · simp [mul_pos_iff,ha,hb,ha.not_gt,hb.not_gt]

theorem selected_side {a d : ℝ} {z w : ℂ} (h : 0 < w.re*a)
    (he : z*w = (d:ℂ)) (hd : d ≠ 0) :
    z.re ≠ 0 ∧ (0 < z.re ↔ 0 < d*a) := by
  have hn := left_ne_zero_of_mul (ne_of_gt h)
  have hw : w ≠ 0 := fun hw => hn (by rw [hw]; rfl)
  have hp := Complex.normSq_pos.mpr hw
  have hz : z.re = d*w.re/Complex.normSq w := by
    rw [(eq_div_iff hw).mpr he,Complex.div_re]
    simp
  rw [hz,div_pos_iff_of_pos_right hp,sign_factor h]
  exact ⟨div_ne_zero (mul_ne_zero hd hn) hp.ne',Iff.rfl⟩

theorem NearCenter.count {r s : Multiset ℂ} {d : ℝ} (h : NearCenter r s)
    (he : s.prod = (d:ℂ)) (hd : d ≠ 0) :
    HyperbolicSpectrum s ∧ unstableRootCount s = unstableRootCount r +
      if 0 < d * (r.erase 0).prod.re then 1 else 0 := by
  obtain ⟨z,w,rfl,hw,hc,hp⟩ := h
  rw [Multiset.prod_cons] at he
  obtain ⟨hn,hz⟩ := selected_side hp he hd
  refine ⟨?_,by simp only [unstable_cons,hc,hz]⟩
  intro u hu
  rcases Multiset.mem_cons.mp hu with rfl | hu
  · exact hn
  · exact hw u hu

theorem center_counts (A : Blocks I) (h : SimpleCenter (spectrumList A)) :
    ∀ᶠ B in 𝓝 A, B.det ≠ 0 → HyperbolicSpectrum (spectrumList B) ∧
      unstableRootCount (spectrumList B) = unstableRootCount (spectrumList A) +
        if 0 < B.det * ((spectrumList A).erase 0).prod.re then 1 else 0 := by
  exact (near_real A h).mono fun B he => he.count (roots_product B)

end CQL.Saddle
