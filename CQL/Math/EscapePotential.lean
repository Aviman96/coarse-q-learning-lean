module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A bounded potential for escape in a pair of expanding coordinates

This is a deterministic estimate for the December 24 three-menu example E.2.
The step uses the full projected increment, including its predictable part.
In particular its square is allowed to be arbitrarily large.
-/

@[expose] public section
noncomputable section

namespace CQL.Escape

/-- Squared Euclidean length. The norm on pairs used elsewhere is the sup norm. -/
def energy (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

def pairing (z r : ℝ × ℝ) : ℝ := z.1 * r.1 + z.2 * r.2

/-- A fixed scale will be used to pass to the limit on convergent paths. -/
def test (q : ℝ) (z : ℝ × ℝ) : ℝ := 1 / (1 + q * energy z)

theorem energy_nonneg (z : ℝ × ℝ) : 0 ≤ energy z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem norm_sq_le_energy (z : ℝ × ℝ) : ‖z‖ ^ 2 ≤ energy z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem continuous_energy : Continuous energy :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

theorem continuous_test {q : ℝ} (hq : 0 ≤ q) : Continuous (test q) :=
  continuous_const.div (continuous_const.add (continuous_const.mul continuous_energy))
    fun z => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (energy_nonneg z))).ne'

@[simp] theorem test_zero (q : ℝ) : test q 0 = 1 := by simp [test, energy]

theorem test_pos {q : ℝ} (hq : 0 ≤ q) (z : ℝ × ℝ) : 0 < test q z :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (energy_nonneg z)))

theorem test_le_one {q : ℝ} (hq : 0 ≤ q) (z : ℝ × ℝ) : test q z ≤ 1 :=
  (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (energy_nonneg z)))).mpr
    (by simpa using mul_nonneg hq (energy_nonneg z))

theorem test_antitone {q q' : ℝ} (hq : 0 ≤ q) (hle : q ≤ q') (z : ℝ × ℝ) :
    test q' z ≤ test q z :=
  one_div_le_one_div_of_le
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (energy_nonneg z)))
    (add_le_add_right (mul_le_mul_of_nonneg_right hle (energy_nonneg z)) _)

private theorem difference {s y a k : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hy' : y = s + 2 * a + k) (ha : a ^ 2 ≤ s * k) :
    (1 / (1 + s)) ^ 2 * (2 * a - 2 * s * k + k / (2 * (1 + y))) ≤
      1 / (1 + s) - 1 / (1 + y) := by
  have hsy : (a + s) ^ 2 ≤ s * y := by rw [hy']; nlinarith only [ha]
  have haux : 0 ≤ 1 / 2 - s + 2 * s * y - 2 * a := by
    nlinarith only [hs, hsy, sq_nonneg (a + s - 1 / 2)]
  have he : (2 * a - 2 * s * k) * (1 + y) + k / 2 ≤ (y - s) * (1 + s) := by
    have hu := mul_nonneg hk haux
    rw [hy'] at hu ⊢
    linarith only [hu, ha]
  have hp : 0 < 1 + s := by positivity
  have ht : 0 < 1 + y := by positivity
  field_simp
  linarith only [he]

private theorem coordinate {y s e η t : ℝ} (hy : 0 ≤ y)
    (hb : y ≤ 2 * s + 2 * e) (ht : t ^ 2 ≤ e) :
    η * |t| - η ^ 2 / 2 - η ^ 2 * s - η ^ 2 * e ≤ e / (2 * (1 + y)) := by
  have hl : 2 * η * |t| - η ^ 2 * (1 + y) ≤ e / (1 + y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [ht, sq_abs t, sq_nonneg (|t| - η * (1 + y))]
  rw [div_mul_eq_div_div_swap]
  linarith only [hl, mul_le_mul_of_nonneg_left hb (sq_nonneg η)]

private theorem prod_le {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_left hb ha).trans hb'

/-- A lower bound in a form affine in the three observables. -/
def change (q h η : ℝ) (z : ℝ × ℝ) (d b e : ℝ) : ℝ :=
  test q z ^ 2 * (q * h) * (2 * d +
    h * (η * b - η ^ 2 / 2 - η ^ 2 * (q * energy z) - (2 * (q * energy z) + η ^ 2) * e))

theorem change_le_sub {q h : ℝ} (hq : 0 ≤ q) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hqh : q * h ≤ 1) (η : ℝ) (z r : ℝ × ℝ) :
    change q h η z (pairing z r) |r.1| (energy r) ≤ test q z - test q (z + h • r) := by
  let s := q * energy z
  let y := q * energy (z + h • r)
  let a := q * h * pairing z r
  let k := q * h * h * energy r
  have hs : 0 ≤ s := mul_nonneg hq (energy_nonneg _)
  have hy : 0 ≤ y := mul_nonneg hq (energy_nonneg _)
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (mul_nonneg hq hh) hh) (energy_nonneg _)
  have he : y = s + 2 * a + k := by
    simp only [s, y, a, k, energy, pairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have ha : a ^ 2 ≤ s * k := by
    have hc : pairing z r ^ 2 ≤ energy z * energy r := by
      unfold pairing energy
      nlinarith only [sq_nonneg (z.1 * r.2 - z.2 * r.1)]
    dsimp only [s, k, a]
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (q * h))]
  have hb : y ≤ 2 * s + 2 * energy r := by
    have h₁ : 2 * a ≤ s + k := by
      by_contra! h
      nlinarith only [ha, sq_nonneg (s - k), hs, hk, h]
    have h₂ : k ≤ energy r :=
      mul_le_of_le_one_left (energy_nonneg _) (prod_le hqh hh hh')
    linarith only [he, h₁, h₂]
  have hco := coordinate (η := η) (t := r.1) hy hb
    (show r.1 ^ 2 ≤ energy r from le_add_of_nonneg_right (sq_nonneg _))
  apply le_trans _ (difference hs hy hk he ha)
  change (1 / (1 + s)) ^ 2 * (q * h) * (2 * pairing z r +
      h * (η * |r.1| - η ^ 2 / 2 - η ^ 2 * s - (2 * s + η ^ 2) * energy r)) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  dsimp only [a, k]
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hco (show 0 ≤ q * h * h by positivity)]
theorem test_mul_le {q : ℝ} (hq : 0 ≤ q) (z : ℝ × ℝ) :
    test q z * (q * energy z) ≤ 1 := by
  rw [test, one_div, inv_mul_le_iff₀ (by have := energy_nonneg z; positivity)]
  simp

theorem sq_test_le_one {q : ℝ} (hq : 0 ≤ q) (z : ℝ × ℝ) : test q z ^ 2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (test_pos hq z).le (test_le_one hq z) 2

theorem sq_test_mul_le {q : ℝ} (hq : 0 ≤ q) (z : ℝ × ℝ) :
    test q z ^ 2 * (q * energy z) ≤ 1 := by
  rw [sq, mul_assoc]
  exact prod_le (test_le_one hq z)
    (mul_nonneg (test_pos hq z).le (mul_nonneg hq (energy_nonneg _))) (test_mul_le hq z)

theorem error_weight {q h : ℝ} (hq : 0 ≤ q) (hh : 0 ≤ h) (hqh : q * h ≤ 1)
    (z : ℝ × ℝ) : test q z ^ 2 * (q * h) * ‖z‖ ≤ Real.sqrt h := by
  apply Real.le_sqrt_of_sq_le
  have hc : test q z ^ 2 * (q * ‖z‖ ^ 2) ≤ 1 := by
    apply le_trans _ (sq_test_mul_le hq z)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sq_le_energy _) hq)
      (sq_nonneg _)
  have hw : test q z ^ 2 * (q * h) ≤ 1 :=
    prod_le (sq_test_le_one hq z) (mul_nonneg hq hh) hqh
  calc
    _ = (test q z ^ 2 * (q * h)) * (test q z ^ 2 * (q * ‖z‖ ^ 2)) * h := by ring
    _ ≤ h := mul_le_of_le_one_left hh (prod_le hw (by positivity) hc)

/-- The two small constants are uniform on the chosen neighborhood. -/
structure Scale (b K : ℝ) where
  η : ℝ
  γ : ℝ
  η_pos : 0 < η
  γ_pos : 0 < γ
  γ_le : γ ≤ 1
  offset : η * (1 / 2 + K) ≤ b / 2
  slope : γ * (η ^ 2 + 2 * K) ≤ 1

def chooseScale {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) : Scale b K := by
  let η := (b / 2) / (1 / 2 + K)
  have hη : 0 < η := by unfold η; positivity
  have hd : 0 < 1 / 2 + K := by positivity
  have he : 0 < 1 + (η ^ 2 + 2 * K) := by positivity
  refine ⟨η, 1 / (1 + (η ^ 2 + 2 * K)), hη, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ he, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · exact (div_mul_cancel₀ _ hd.ne').le
  · rw [one_div, inv_mul_le_iff₀ he, mul_one]
    exact le_add_of_nonneg_left zero_le_one

/-- The expected radial term pays for the noise away from the core, while
the absolute first-coordinate moment supplies a strictly positive cost there. -/
theorem Scale.lower {b K : ℝ} (t : Scale b K) (hK : 0 ≤ K) {q h : ℝ}
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hqh : q * h ≤ t.γ)
    (z : ℝ × ℝ) {d a e u : ℝ} (hu : 0 ≤ u) (hd : energy z / 2 - ‖z‖ * u ≤ d)
    (ha : b ≤ a) (he : e ≤ K) :
    t.η * b / 2 * q * h ^ 2 * test q z ^ 2 - 2 * Real.sqrt h * u ≤
      change q h t.η z d a e := by
  have hz := energy_nonneg z
  have hη := t.η_pos
  have hc : t.η * b / 2 ≤ t.η * a - t.η ^ 2 / 2 - t.η ^ 2 * K := by
    linarith only [mul_le_mul_of_nonneg_left t.offset hη.le,
      mul_le_mul_of_nonneg_left ha hη.le]
  have hs : q * h * (t.η ^ 2 + 2 * K) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hqh (by positivity)).trans t.slope
  have he' := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * (q * energy z) + t.η ^ 2 by positivity)
  have hl : h * (t.η * b / 2) - 2 * ‖z‖ * u ≤ 2 * d +
      h * (t.η * a - t.η ^ 2 / 2 - t.η ^ 2 * (q * energy z) -
        (2 * (q * energy z) + t.η ^ 2) * e) := by
    linarith only [hd, mul_le_mul_of_nonneg_left hc hh, mul_le_mul_of_nonneg_right hs hz,
      mul_le_mul_of_nonneg_left he' hh]
  have hw := error_weight hq hh (hqh.trans t.γ_le) z
  unfold change
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ test q z ^ 2 * (q * h)))
  linarith only [mul_le_mul_of_nonneg_right hw hu]

end CQL.Escape
