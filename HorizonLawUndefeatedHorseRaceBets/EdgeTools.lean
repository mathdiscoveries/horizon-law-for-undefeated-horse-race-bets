/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.PairCriterion
public import HorizonLawUndefeatedHorseRaceBets.UpperBound
public import HorizonLawUndefeatedHorseRaceBets.Rotation

/-!
# Tools for the edges of the simplex

The horizons of every race with at least three horses of positive probability are bounded, and the
condition of the two-horse criterion is a bound on `r ^ 2 n ^ 3`.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {m : ℕ}

/-- The horizons of a race of at least three horses, all of positive probability, are bounded. -/
theorem horizons_bddAbove (hm : 3 ≤ m) {p o : Fin m → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (ho : ∀ i, 0 < o i) : BddAbove (horizons p o) := by
  obtain ⟨C, hC, hb⟩ := group_bound
  set u : Fin m := ⟨0, by omega⟩
  set v : Fin m := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hr := rest_pos hm hp h1 huv
  have hu := hp u
  have hv := hp v
  set d := min (min (p u) (p v)) (1 - p u - p v) with hd
  have d0 : 0 < d := lt_min (lt_min hu hv) hr
  have d1 : d ≤ p u := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ p v := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : d ≤ 1 - p u - p v := min_le_right _ _
  refine bddAbove_of_cube (a := d * d ^ 2) (C := C) (by positivity) fun n hn => ?_
  obtain ⟨hn1, b, hbet, hund⟩ := hn
  have hx := (undefeated_iff_isMedianPoint (fun i => (hp i).le) ho hbet).mp hund
  have g := hb m n p (fun i => (n : ℝ) * b i) {u} {v} d d d0.le d0 (by simpa using huv)
  simp only [Finset.sum_singleton] at g
  exact g d1 d2 d3 (by linarith) (by linarith) (by linarith) h1 hn1
    (fun i => mul_nonneg (Nat.cast_nonneg n) (hbet.1 i)) hx

theorem centre_class (n : ℕ) (q : ℝ) : ((centre n q : ℝ) : UnitAddCircle) =
    (((n : ℝ) * q : ℝ) : UnitAddCircle) - phase q := by
  rw [phase, ← AddCircle.coe_sub, centre]

/-- The square of `n r √(2 π n w)`. This product appears when the denominator of the peak is cleared
in `half_le_peak_iff`. -/
theorem sq_mul_sqrt {n : ℕ} {r w : ℝ} (hw : 0 ≤ (n : ℝ) * w) :
    (n * r * √(2 * π * (n * w))) ^ 2 = 2 * π * w * (r ^ 2 * (n : ℝ) ^ 3) := by
  rw [mul_pow, sq_sqrt (by have := pi_pos; positivity)]; ring

/-- The comparison with the peak, as a bound on `r ^ 2 n ^ 3`. -/
theorem half_le_peak_iff {n : ℕ} {r w a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hw : 0 < (n : ℝ) * w) :
    n * r / 2 ≤ a * peak (n * w) ↔ 2 * π * w * (r ^ 2 * (n : ℝ) ^ 3) ≤ 4 * a ^ 2 := by
  have hs : 0 < √(2 * π * (n * w)) := sqrt_pos.mpr (by have := pi_pos; positivity)
  rw [peak, mul_one_div, le_div_iff₀ hs, ← sq_mul_sqrt hw.le,
    show 4 * a ^ 2 = (2 * a) ^ 2 by ring, pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by norm_num)]
  constructor <;> intro h <;> linarith

end HorizonLawUndefeatedHorseRaceBets
