module

public import CQL.Math.EulerComparison
public import CQL.Math.EulerTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-window tracking at arbitrary real starting times. The start may fall
inside a mesh interval and the terminal time may fall inside a different
one. The comparison solution is allowed to depend on the real starting time. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology NNReal

namespace CQL.TimeMesh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (M : TimeMesh)

theorem grid_tracks_window (a p : ℕ → E) (F : E → E) (Y : ℝ → ℝ → E) {T : ℝ} (hT : 0 < T)
    (hstep : Tendsto M.step atTop (𝓝 0)) {pLim : E} (hp : Tendsto p atTop (𝓝 pLim))
    (ha : ∀ k, a (k+1)-a k = M.step k • F (a k) + (p (k+1)-p k))
    (hinit : Tendsto (fun t => dist (a (M.index t)) (Y t 0)) atTop (𝓝 0))
    (K : Set E) (haloc : ∀ᶠ k in atTop, a k ∈ K)
    (hloc : ∀ᶠ t in atTop, ∀ u ∈ Icc 0 (T+1), Y t u ∈ K ∧
      HasDerivWithinAt (Y t) (F (Y t u)) (Icc 0 (T+1)) u)
    {L : ℝ≥0} (hL : LipschitzOnWith L F K) {B : ℝ} (hB : 0 ≤ B) (hfield : ∀ y ∈ K, ‖F y‖ ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ h ∈ Icc 0 T, dist (a (M.index (t+h))) (Y t h) < ε := by
  let C := (1+(2*(L:ℝ)+L*B)*(T+1))*Real.exp (L*(T+1)) + 2 + 2*B
  have hC : 0 < C := by dsimp [C]; positivity
  let η := min 1 (ε/(2*C))
  have hη : 0 < η := lt_min one_pos (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hεη : C*η < ε := by
    have he := (le_div_iff₀ (show 0 < 2*C by positivity)).mp (min_le_right 1 (ε/(2*C)))
    dsimp only [η]
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hstep.eventually_lt_const hη).and
    ((Metric.tendsto_nhds.mp hp η hη).and haloc))
  filter_upwards [M.tendsto_index.eventually_ge_atTop N, hinit.eventually_lt_const hη,
    hloc, eventually_ge_atTop (0:ℝ)] with t hnt hstart hY ht h hh
  let n := M.index t
  let m := M.index (t+h)
  let clock := fun j => M.time j - M.time n
  have nle : n ≤ m := M.index_mono ht (le_add_of_nonneg_right hh.1)
  have nearN := M.index_bounds ht
  have nearM := M.index_bounds (add_nonneg ht hh.1)
  have nmesh : M.step n ≤ η := (hN n hnt).1.le
  have mmesh : M.step m ≤ η := (hN m (hnt.trans nle)).1.le
  have timeN : M.time n ≤ t ∧ t ≤ M.time n + η := ⟨nearN.1, by
    change M.time n ≤ t ∧ t < M.time (n+1) at nearN
    dsimp [step] at nmesh
    linarith⟩
  have timeM : M.time m ≤ t+h ∧ t+h ≤ M.time m + η := ⟨nearM.1, by
    change M.time m ≤ t+h ∧ t+h < M.time (m+1) at nearM
    dsimp [step] at mmesh
    linarith⟩
  have duration : clock m ≤ T+1 := by dsimp [clock]; linarith [hh.2,timeM.1,timeN.2]
  have cmem {j : ℕ} (hnj : n ≤ j) (hjm : j ≤ m) : clock j ∈ Icc 0 (T+1) :=
    ⟨sub_nonneg.mpr (M.strict.monotone hnj), (sub_le_sub_right (M.strict.monotone hjm) _).trans duration⟩
  have hd := fun u hu => (hY u hu).2
  have hvel := fun u hu => hfield _ (hY u hu).1
  have fieldLip {v w : E} (hv : v ∈ K) (hw : w ∈ K) : ‖F v-F w‖ ≤ L*‖v-w‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul _ hv _ hw
  let b := fun j => Y t (clock j)
  have trunc (j : ℕ) (hj : j ∈ Finset.Ico n m) :
      ‖b (j+1)-b j-M.step j • F (b j)‖ ≤ M.step j*((L:ℝ)*B*η) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    have hclock : clock (j+1)-clock j = M.step j := by dsimp [clock,step]; ring
    have hode := ode_euler_error hd hvel L.property hB
      (fun s hs u hu' => fieldLip (hY u hu').1 (hY s hs).1)
      (cmem hl hu.le).1 (sub_nonneg.mp (hclock ▸ (M.step_pos j).le))
      (cmem (hl.trans (Nat.le_succ j)) (Nat.succ_le_iff.mpr hu)).2
    rw [hclock] at hode
    exact hode.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN j (hnt.trans hl)).1.le
      (mul_nonneg L.property hB)) (M.step_pos j).le)
  have noise (j : ℕ) (hj : j ∈ Finset.Icc n m) : ‖p j-p n‖ ≤ 2*η := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (p j) pLim + dist pLim (p n) := dist_triangle _ _ _
      _ ≤ 2*η := by rw [dist_comm pLim]; linarith [(hN j (hnt.trans (Finset.mem_Icc.mp hj).1)).2.1, (hN n hnt).2.1]
  have cmp := M.grid_comparison F a b p nle L.property (show 0 ≤ 2*η by positivity)
    (show 0 ≤ (L:ℝ)*B*η by positivity) (fun j _ => ha j) trunc
    (fun j hj => fieldLip (hN j (hnt.trans (Finset.mem_Ico.mp hj).1)).2.2
      (hY _ (cmem (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le)).1) noise
  have hi : ‖a n-b n‖ ≤ η := by simpa [b,clock,n,dist_eq_norm] using hstart.le
  have cmp' : ‖a m-b m‖ ≤ (η + ((L:ℝ)*(2*η)+L*B*η)*(T+1))*Real.exp (L*(T+1)) + 2*η := by
    have rho : 0 ≤ (L:ℝ)*(2*η)+L*B*η :=
      add_nonneg (mul_nonneg L.property (mul_nonneg (by norm_num) hη.le))
        (mul_nonneg (mul_nonneg L.property hB) hη.le)
    have e1 := add_le_add hi (mul_le_mul_of_nonneg_left duration rho)
    have e2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left duration L.property)
    exact cmp.trans (add_le_add (mul_le_mul e1 e2 (Real.exp_pos _).le
      (add_nonneg hη.le (mul_nonneg rho (by linarith)))) le_rfl)
  have timeError : |h-clock m| ≤ 2*η := by
    apply abs_le.mpr
    dsimp [clock]
    constructor <;> linarith [timeN.1,timeN.2,timeM.1,timeM.2]
  have smooth := ode_displacement hd hvel (cmem nle le_rfl) ⟨hh.1,hh.2.trans (by linarith)⟩
  calc
    _ ≤ dist (a m) (b m) + dist (b m) (Y t h) := dist_triangle _ _ _
    _ ≤ ((η+((L:ℝ)*(2*η)+L*B*η)*(T+1))*Real.exp (L*(T+1))+2*η) + B*(2*η) := by
      rw [dist_eq_norm, dist_comm (b m), dist_eq_norm]
      exact add_le_add cmp' (smooth.trans (mul_le_mul_of_nonneg_left timeError hB))
    _ = C*η := by dsimp [C]; ring
    _ < ε := hεη

end CQL.TimeMesh
