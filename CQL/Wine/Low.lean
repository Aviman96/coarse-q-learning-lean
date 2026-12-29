module

public import CQL.Wine.Branches
public import CQL.Wine.Strict
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Low singleton payoffs, selection and stability

December 24, lines 739 and 3918–3933. The same three branches are
used for exhaustion, local stability, spectra and the welfare limits.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

def chianti (β : Sensitivity) := means 0 (chiantiShare β)
def bordeaux (β : Sensitivity) := means 0 (bordeauxShare β)
def middle (β : Sensitivity) := means 0 (saddleShare β)

variable {β : Sensitivity}

theorem low_continuity :
    ContinuousOn chianti {β | Large β} ∧ ContinuousOn middle {β | Large β} ∧
    ContinuousOn bordeaux {β | Large β} :=
  ⟨low_continuous le_rfl (by norm_num : (1:ℝ)/4 ≤ 1) (fun _ => chianti_located),
   low_continuous (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/2 ≤ 1) (fun _ => saddle_located),
   low_continuous (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (fun _ => bordeaux_located)⟩

theorem low_sve (h : Large β) : IsSVE (tree 0) β (chianti β) ∧
    IsSVE (tree 0) β (middle β) ∧ IsSVE (tree 0) β (bordeaux β) :=
  ⟨(chianti_located h).root.sve, (saddle_located h).root.sve, (bordeaux_located h).root.sve⟩

theorem low_order (h : Large β) :
    share β (chianti β) < share β (middle β) ∧ share β (middle β) < share β (bordeaux β) := by
  unfold chianti middle bordeaux
  rw [(chianti_located h).root.share_eq, (saddle_located h).root.share_eq,
    (bordeaux_located h).root.share_eq]
  exact low_shares h

theorem low_rankings (h : Large β) :
    chianti β 0 < chianti β 1 ∧ bordeaux β 1 < bordeaux β 0 := by
  have hc := (chianti_located h).mem
  have hb := (bordeaux_located h).mem
  have hm := (low_gap_zero mixedShare_unit).2.mpr rfl
  constructor
  · exact sub_neg.mp ((low_strictMono (Ioo_subset_Icc_self (chianti_located h).root.mem)
      mixedShare_unit (hc.2.trans mixedShare_mem.1)).trans_eq hm)
  · exact sub_pos.mp (hm.symm.trans_lt (low_strictMono mixedShare_unit
      (Ioo_subset_Icc_self (bordeaux_located h).root.mem) (mixedShare_mem.2.trans hb.1)))

theorem low_iff (h : Large β) (v : Valuation Label) :
    IsSVE (tree 0) β v ↔ v = chianti β ∨ v = middle β ∨ v = bordeaux β := by
  constructor
  · intro hv
    have e := (sve_iff _ _ _).mp hv
    rcases (low_root_iff h _).mp (root_of_sve hv) with he | he | he
    · exact Or.inl (e.trans (congrArg (means 0) he))
    · exact Or.inr (Or.inl (e.trans (congrArg (means 0) he)))
    · exact Or.inr (Or.inr (e.trans (congrArg (means 0) he)))
  · rintro (rfl | rfl | rfl)
    · exact (low_sve h).1
    · exact (low_sve h).2.1
    · exact (low_sve h).2.2

theorem low_dynamics (h : Large β) :
    Stable 0 β (chianti β) ∧ Saddle 0 β (middle β) ∧ Stable 0 β (bordeaux β) := by
  have hc := chianti_located h
  have hs := saddle_located h
  have hb := bordeaux_located h
  refine ⟨stable_of_negative hc.root.sve ?_, saddle_of_positive ?_, stable_of_negative hb.root.sve ?_⟩
  · rw [chianti, hc.root.share_eq]
    exact outer_negative h (Or.inl (Ioo_subset_Icc_self hc.mem)) hc.root
  · rw [middle, hs.root.share_eq]
    exact middle_positive h (Ioo_subset_Icc_self hs.mem)
  · rw [bordeaux, hb.root.share_eq]
    exact outer_negative h (Or.inr (Ioo_subset_Icc_self hb.mem)) hb.root

theorem chianti_limit : Tendsto chiantiShare atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_large.mono fun _ h => (chianti_located h).mem.1.le) ?_
    bound_limits.1
  filter_upwards [eventually_large] with β h
  have hc := chianti_located h
  exact hc.root.share_eq.symm.trans_le (left_small β (Ioo_subset_Icc_self hc.mem))

theorem bordeaux_limit : Tendsto bordeauxShare atTop (𝓝 1) := by
  have ht : Tendsto (fun β => 1 - bordeauxShare β) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_large.mono fun _ h =>
      sub_nonneg.mpr (bordeaux_located h).mem.2.le) ?_ bound_limits.1
    filter_upwards [eventually_large] with β h
    have hb := bordeaux_located h
    have he := right_small β (Ioo_subset_Icc_self hb.mem)
    rwa [show Real.sigmoid (β * gap 0 (bordeauxShare β)) = _ from hb.root] at he
  simpa only [sub_zero, sub_sub_cancel] using ht.const_sub 1

theorem middle_limit : Tendsto saddleShare atTop (𝓝 mixedShare) := by
  refine interior_limit (eventually_large.mono fun _ h => (saddle_located h).root) ?_
    (fun _ h => (low_gap_zero h).2.mp)
  filter_upwards [eventually_large] with β h
  have hs := (saddle_located h).mem
  exact ⟨hs.1.le, by linarith [hs.2]⟩

theorem low_limits :
    Tendsto chianti atTop (𝓝 ![0,1/2]) ∧
    Tendsto middle atTop (𝓝 (fun _ => 1 - 1 / Real.sqrt 3)) ∧
    Tendsto bordeaux atTop (𝓝 ![1,0]) := by
  have hc := (means_continuous 0 (q := 0) (by norm_num)).tendsto.comp chianti_limit
  have hb := (means_continuous 0 (q := 1) (by norm_num)).tendsto.comp bordeaux_limit
  have hs := (means_continuous 0 mixedShare_unit).tendsto.comp middle_limit
  rw [low_mixed_means] at hs
  rw [show means 0 0 = ![0, 1/2] by funext i; fin_cases i <;> norm_num [means]] at hc
  rw [show means 0 1 = ![1, 0] by funext i; fin_cases i <;> norm_num [means]] at hb
  exact ⟨hc,hs,hb⟩

theorem low_choice_limits :
    Tendsto (fun β => logit β (chianti β) {0, 1} 0) atTop (𝓝 0) ∧
    Tendsto (fun β => logit β (middle β) {0, 1} 0) atTop (𝓝 mixedShare) ∧
    Tendsto (fun β => logit β (bordeaux β) {0, 1} 0) atTop (𝓝 1) := by
  refine ⟨chianti_limit.congr' ?_, middle_limit.congr' ?_, bordeaux_limit.congr' ?_⟩
  · filter_upwards [eventually_large] with β h
    exact (chianti_located h).root.share_eq.symm.trans (share_eq_logit _ _)
  · filter_upwards [eventually_large] with β h
    exact (saddle_located h).root.share_eq.symm.trans (share_eq_logit _ _)
  · filter_upwards [eventually_large] with β h
    exact (bordeaux_located h).root.share_eq.symm.trans (share_eq_logit _ _)

theorem low_eigen_limits (p : Sensitivity → Valuation Label)
    (hp : p = chianti ∨ p = bordeaux) :
    Tendsto (fun β => gain β (share β (p β))) atTop (𝓝 0) ∧
    Tendsto (fun β => eigen 0 β (share β (p β))) atTop (𝓝 (-1)) := by
  apply outer_gain_limit
  filter_upwards [eventually_large] with β h
  rcases hp with rfl | rfl
  · rw [chianti, (chianti_located h).root.share_eq]
    exact ⟨(chianti_located h).root, Or.inl (Ioo_subset_Icc_self (chianti_located h).mem)⟩
  · rw [bordeaux, (bordeaux_located h).root.share_eq]
    exact ⟨(bordeaux_located h).root, Or.inr (Ioo_subset_Icc_self (bordeaux_located h).mem)⟩

end CQL.Wine
