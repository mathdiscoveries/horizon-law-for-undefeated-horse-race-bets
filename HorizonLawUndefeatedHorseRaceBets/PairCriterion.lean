/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.TwoHorses
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# When two horses decide the race

Two horses share the probability `1 - r` in the ratio `q : 1 - q`. A horizon `n` with small `n r`
and a large variance `n q (1 - q)` has an undefeated bet, up to small errors, exactly when `n r / 2`
is at most the Gaussian peak times `1 / 2 - |k - centre n q|` for some integer `k`. The two
directions are stated separately.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

theorem one_sub_mul_le_pow {r : ℝ} (hr : r ≤ 1) (n : ℕ) : 1 - n * r ≤ (1 - r) ^ n := by
  have := one_add_mul_le_pow (a := -r) (by linarith) n
  have e : 1 + (n : ℝ) * -r = 1 - n * r := by ring
  rw [e, ← sub_eq_add_neg] at this
  exact this

theorem one_add_mul_pow_le {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1) (n : ℕ) :
    (1 + n * r) * (1 - r) ^ n ≤ 1 := by
  have h1 := one_add_mul_le_pow (a := r) (by linarith) n
  have h2 : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  calc _ ≤ (1 + r) ^ n * (1 - r) ^ n := mul_le_mul_of_nonneg_right h1 h2
    _ = (1 - r ^ 2) ^ n := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg r])

theorem pair_self {m : ℕ} (u v : Fin m) (q : ℝ) : pair u v q u = q := by simp [pair]

theorem peak_le_half {V : ℝ} (hV : 1 ≤ V) : peak V ≤ 1 / 2 := by
  rw [peak]
  refine one_div_le_one_div_of_le (by norm_num) (le_sqrt_of_sq_le ?_)
  calc (2 : ℝ) ^ 2 ≤ 2 * 3 * 1 := by norm_num
    _ ≤ 2 * π * V := by gcongr; exact pi_gt_three.le

/-- The sufficient condition, used for both lower bounds. -/
theorem pair_sufficient : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (p o : Fin m → ℝ) (u v : Fin m) (r q : ℝ)
    (k : ℤ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → u ≠ v → 0 ≤ r → r ≤ 1 → 0 ≤ q →
    q ≤ 1 → p u = (1 - r) * q → p v = (1 - r) * (1 - q) → 1 ≤ n * (q * (1 - q)) →
    |n * q - k| ≤ 3 →
    0 ≤ peak (n * (q * (1 - q))) * (1 / 2 - |k - centre n q|) - C / (n * (q * (1 - q))) →
    n * r * (1 / 2 + (peak (n * (q * (1 - q))) * (1 / 2 - |k - centre n q|) -
      C / (n * (q * (1 - q))))) ≤
      peak (n * (q * (1 - q))) * (1 / 2 - |k - centre n q|) - C / (n * (q * (1 - q))) →
    n ∈ pairHorizons p o u v := by
  obtain ⟨C, hC, h⟩ := binomial_expansion
  refine ⟨C, hC, fun m n p o u v r q k hp h1 ho huv hr0 hr hq0 hq1 hu hv hV hk hb0 hb => ?_⟩
  have hbet := isBet_pair huv hq0 hq1
  have g := h m n (pair u v q) u k hbet.1 hbet.2
  rw [pair_self] at g
  obtain ⟨g1, g2⟩ := g hV hk
  set V := (n : ℝ) * (q * (1 - q)) with hVdef
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hVdef; linarith
    · exact hn
  have hpk := peak_pos (by linarith : 0 < V)
  set b := peak V * (1 / 2 - |k - centre n q|) - C / V with hbdef
  have t1 := mul_le_mul_of_nonneg_left (le_abs_self ((k : ℝ) - centre n q)) hpk.le
  have t2 := mul_le_mul_of_nonneg_left (neg_abs_le ((k : ℝ) - centre n q)) hpk.le
  have b1 : 1 / 2 + b ≤ mass n (pair u v q) {w | runSumInt (ind u) w ≤ k} := by
    have := (abs_le.mp g1).1
    linarith
  have b2 : 1 / 2 + b ≤ mass n (pair u v q) {w | k ≤ runSumInt (ind u) w} := by
    have := (abs_le.mp g2).1
    linarith
  have hpow := one_sub_mul_le_pow hr n
  have key : 1 / 2 ≤ (1 - r) ^ n * (1 / 2 + b) := by
    calc 1 / 2 ≤ (1 - n * r) * (1 / 2 + b) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by linarith)
  have hr' : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  exact mem_pairHorizons hp h1 ho hn huv hr hu hv k
    (key.trans (mul_le_mul_of_nonneg_left b1 hr')) (key.trans (mul_le_mul_of_nonneg_left b2 hr'))

/-- The necessary condition, used for the upper bound at an edge. -/
theorem pair_necessary : ∃ C V₀ : ℝ, 0 < C ∧ 1 ≤ V₀ ∧ ∀ (m n : ℕ) (p x : Fin m → ℝ) (u v : Fin m)
    (r q : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, 0 ≤ x i) → IsMedianPoint n p x → u ≠ v →
    0 ≤ r → r ≤ 1 → 0 ≤ q → q ≤ 1 → p u = (1 - r) * q → p v = (1 - r) * (1 - q) →
    V₀ ≤ n * (q * (1 - q)) → n * r < 1 / 2 → ∃ k : ℤ,
    n * r / 2 ≤ peak (n * (q * (1 - q))) * (1 / 2 - |k - centre n q|) +
      C / (n * (q * (1 - q))) := by
  obtain ⟨C, hC, h⟩ := binomial_expansion
  obtain ⟨V₀, hV₀, hmed⟩ := median_near_mean
  refine ⟨C, V₀, hC, hV₀, fun m n p x u v r q hp h1 hx0 hx huv hr0 hr hq0 hq1 hu hv hV hnr => ?_⟩
  have hbet := isBet_pair huv hq0 hq1
  have hpow := one_sub_mul_le_pow hr n
  obtain ⟨a1, a2⟩ := pair_of_isMedianPoint hp h1 hx0 hx huv hu hv (by linarith) hq0 hq1
  set k := ⌊x u⌋ with hk
  refine ⟨k, ?_⟩
  have hr' : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have hr1 : (1 - r) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hP1 := mass_nonneg (n := n) hbet.1 {w : Fin n → Fin m | runSumInt (ind u) w ≤ k}
  have hP2 := mass_nonneg (n := n) hbet.1 {w : Fin n → Fin m | k ≤ runSumInt (ind u) w}
  have c1 : 1 / 2 ≤ mass n (pair u v q) {w | runSumInt (ind u) w ≤ k} :=
    a1.trans (mul_le_of_le_one_left hP1 hr1)
  have c2 : 1 / 2 ≤ mass n (pair u v q) {w | k ≤ runSumInt (ind u) w} :=
    a2.trans (mul_le_of_le_one_left hP2 hr1)
  have hnear : |n * q - (k : ℝ)| ≤ 3 := by
    have g := hmed m n (pair u v q) u k hbet.1 hbet.2
    rw [pair_self] at g
    refine g hV ?_ ?_
    · have e := mass_add_compl (n := n) hbet.2 {w | runSumInt (ind u) w ≤ k}
      have e2 : ({w | runSumInt (ind u) w ≤ k}ᶜ : Set (Fin n → Fin m)) =
          {w | (k : ℝ) < (runSumInt (ind u) w : ℝ)} := by
        ext w; simp
      rw [e2] at e; linarith
    · have e := mass_add_compl (n := n) hbet.2 {w | k ≤ runSumInt (ind u) w}
      have e2 : ({w | k ≤ runSumInt (ind u) w}ᶜ : Set (Fin n → Fin m)) =
          {w | (runSumInt (ind u) w : ℝ) < (k : ℝ)} := by
        ext w; simp
      rw [e2] at e; linarith
  have g := h m n (pair u v q) u k hbet.1 hbet.2
  rw [pair_self] at g
  obtain ⟨g1, g2⟩ := g (hV₀.trans hV) hnear
  set V := (n : ℝ) * (q * (1 - q)) with hVdef
  have hle := one_add_mul_pow_le hr0 hr n
  have hnr0 : 0 ≤ (n : ℝ) * r := by positivity
  have gain : ∀ M : ℝ, 0 ≤ M → 1 / 2 ≤ (1 - r) ^ n * M → n * r / 2 ≤ M - 1 / 2 := by
    intro M hM hM2
    have s1 := mul_le_mul_of_nonneg_left hM2 (by linarith : 0 ≤ 1 + n * r)
    have s2 := mul_le_mul_of_nonneg_right hle hM
    linarith
  have d1 := gain _ hP1 a1
  have d2 := gain _ hP2 a2
  have e1 := (abs_le.mp g1).2
  have e2 := (abs_le.mp g2).2
  rcases abs_cases ((k : ℝ) - centre n q) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith

end HorizonLawUndefeatedHorseRaceBets
