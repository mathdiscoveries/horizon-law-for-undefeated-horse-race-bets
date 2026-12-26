/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Grouping
public import HorizonLawUndefeatedHorseRaceBets.HalfSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The uniform upper bound for the last horizon

For `m ≥ 3` horses with positive win probabilities that add up to `1` and positive odds, the
horizons with an undefeated bet are bounded. If `p` is in decreasing order, `1 + N(p)` is at most an
absolute multiple of the scale `Q(p)`.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {m : ℕ}

/-- The number `(1 - p_u) (1 - p_u - p_v) ^ 2`, whose power `-1 / 3` is the scale. -/
def rarity (p : Fin m → ℝ) (u v : Fin m) : ℝ := (1 - p u) * (1 - p u - p v) ^ 2

theorem rest_pos (hm : 3 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    {u v : Fin m} (huv : u ≠ v) : 0 < 1 - p u - p v := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin m, w ∉ ({u, v} : Finset (Fin m)) := by
    by_contra hcon
    push Not at hcon
    have h2 := Finset.card_le_card (fun i _ => hcon i : (Finset.univ : Finset (Fin m)) ⊆ {u, v})
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := Finset.card_le_two (a := u) (b := v)
    omega
  have h3 : ∑ i ∈ insert w ({u, v} : Finset (Fin m)), p i ≤ 1 := by
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (hp i).le
  rw [Finset.sum_insert hw, Finset.sum_pair huv] at h3
  linarith [hp w]

theorem rarity_pos (hm : 3 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    {u v : Fin m} (huv : u ≠ v) : 0 < rarity p u v ∧ rarity p u v ≤ 1 := by
  have h2 := rest_pos hm hp h1 huv
  have hu := hp u
  have hv := hp v
  have h3 : 0 < 1 - p u := by linarith
  refine ⟨mul_pos h3 (by positivity), ?_⟩
  calc rarity p u v ≤ 1 * 1 ^ 2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ h2.le (by linarith) 2) (by positivity)
          (by norm_num)
    _ = 1 := by norm_num

/-- The scale is the power `-1 / 3`, so its cube is the inverse. -/
theorem rpow_neg_third {a : ℝ} (ha : 0 < a) :
    0 < a ^ (-(1 / 3) : ℝ) ∧ (a ^ (-(1 / 3) : ℝ)) ^ 3 * a = 1 := by
  refine ⟨rpow_pos_of_pos ha _, ?_⟩
  rw [← rpow_natCast, ← rpow_mul ha.le]
  norm_num
  rw [rpow_neg_one]
  field_simp

/-- Every horizon with an undefeated bet, for horses `u` and `v` that are the two most likely. -/
theorem horizons_cube_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (p o : Fin m → ℝ) (u v : Fin m), 3 ≤ m →
    u ≠ v → (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → p v ≤ p u →
    (∀ i, i ≠ u → p i ≤ p v) → ∀ n ∈ horizons p o, (n : ℝ) ^ 3 * rarity p u v ≤ C := by
  obtain ⟨C, hC, h⟩ := median_horizon_bound
  refine ⟨C, hC, fun m p o u v hm huv hp h1 ho hvu hle n hn => ?_⟩
  obtain ⟨hn1, b, hb, hund⟩ := hn
  have hx := (undefeated_iff_isMedianPoint (fun i => (hp i).le) ho hb).mp hund
  exact h m n p _ u v huv hp h1 hvu hle (rest_pos hm hp h1 huv) hn1
    (fun i => mul_nonneg (Nat.cast_nonneg n) (hb.1 i)) hx

theorem bddAbove_of_cube {s : Set ℕ} {a C : ℝ} (ha : 0 < a)
    (h : ∀ n ∈ s, (n : ℝ) ^ 3 * a ≤ C) : BddAbove s := by
  refine ⟨⌈C / a⌉₊, fun n hn => ?_⟩
  have h1 := h n hn
  rw [← le_div_iff₀ ha] at h1
  have h2 : (n : ℝ) ≤ C / a := by
    refine le_trans ?_ h1
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    exact_mod_cast this
  exact_mod_cast h2.trans (Nat.le_ceil _)

/-- The upper half of the uniform law, with the boundedness of the set of horizons. -/
theorem uniform_upper : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (p o : Fin m → ℝ) (u v : Fin m), 3 ≤ m →
    u ≠ v → (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → p v ≤ p u →
    (∀ i, i ≠ u → p i ≤ p v) → BddAbove (horizons p o) ∧
      1 + (lastHorizon p o : ℝ) ≤ C * rarity p u v ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C, hC, h⟩ := horizons_cube_bound
  refine ⟨2 + C, by positivity, fun m p o u v hm huv hp h1 ho hvu hle => ?_⟩
  have hb := h m p o u v hm huv hp h1 ho hvu hle
  obtain ⟨r0, r1⟩ := rarity_pos hm hp h1 huv
  obtain ⟨q0, q1⟩ := rpow_neg_third r0
  set a := rarity p u v
  set Q := a ^ (-(1 / 3) : ℝ)
  have hQ1 : 1 ≤ Q := by
    by_contra hcon
    have h2 : Q ^ 3 < 1 := pow_lt_one₀ q0.le (not_le.mp hcon) (by norm_num)
    have : Q ^ 3 * a < 1 := by
      calc _ ≤ Q ^ 3 * 1 := by gcongr
        _ < 1 := by linarith
    linarith
  have hbdd := bddAbove_of_cube r0 hb
  refine ⟨hbdd, ?_⟩
  have hN : (lastHorizon p o : ℝ) ≤ (1 + C) * Q := by
    rcases Set.eq_empty_or_nonempty (horizons p o) with he | hne
    · have : lastHorizon p o = 0 := by rw [lastHorizon, he]; simp
      rw [this, Nat.cast_zero]; positivity
    · have hmem : lastHorizon p o ∈ horizons p o := Nat.sSup_mem hne hbdd
      have h3 := hb _ hmem
      set N := (lastHorizon p o : ℝ)
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have h4 : N ^ 3 = N ^ 3 * a * Q ^ 3 := by
        rw [mul_assoc, mul_comm a, q1, mul_one]
      rw [h4, mul_pow]
      refine mul_le_mul_of_nonneg_right (h3.trans ?_) (by positivity)
      nlinarith [sq_nonneg C, pow_pos hC 3]
  linarith

end HorizonLawUndefeatedHorseRaceBets
