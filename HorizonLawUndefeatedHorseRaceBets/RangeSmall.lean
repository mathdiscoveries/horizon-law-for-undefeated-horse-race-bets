/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.SmallExpansion
public import HorizonLawUndefeatedHorseRaceBets.TwoHorses

/-!
# Three horses when the rarest one wins rarely

The three probabilities are positive and in decreasing order (`Sorted c q`), `n ≥ 1`, and the
expected number `n c` of wins of the rarest horse is bounded. The file bounds `n q (n c) ^ 2` for a
median point. Let `W = n q (1 - q)`. Bounded `W` are treated directly. For sufficiently large `W`, a
median point makes the mean of `gaussSign (u (N - y))` small for every real `u`, where `N` is the
number of wins of the rarest horse and `y ≥ 0` is the coordinate of the median point at that horse.
The third order expansion in `u` shows that `n c` is close to `y`. This gives a lower bound for the
absolute value of the third moment of `N - y`, and the expansion gives an upper bound. This replaces
the first two ranges of Section 3 of the written proof.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real MeasureTheory

variable {n : ℕ}

theorem sum_exp_records (p : Fin 3 → ℝ) : ∑ w : Fin n → Fin 3,
    recordProb p w * exp (runSumInt (ind 2) w) = (p 0 + p 1 + p 2 * exp 1) ^ n := by
  have h := sum_prod_records (n := n) fun i => p i * exp ((ind (2 : Fin 3) i : ℤ) : ℝ)
  rw [Fin.sum_univ_three] at h
  have e : ∀ w : Fin n → Fin 3, recordProb p w * exp (runSumInt (ind 2) w) =
      ∏ t, p (w t) * exp ((ind (2 : Fin 3) (w t) : ℤ) : ℝ) := fun w => by
    rw [Finset.prod_mul_distrib, ← exp_sum, recordProb, runSumInt]; push_cast; rfl
  rw [Finset.sum_congr rfl fun w _ => e w, h]
  simp [ind]

/-- The coordinate of a median point at the rarest horse is bounded, and it is zero if that horse is
expected to win rarely. -/
theorem median_third {c q : ℝ} {x : Fin 3 → ℝ} (h : Sorted c q)
    (hx : IsMedianPoint n (tri c q) x) (hx0 : 0 ≤ x 2) :
    x 2 ≤ 2 * exp (2 * (n * c)) ∧ (n * c < 1 / 6 → x 2 = 0) := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have hsum : ∑ w : Fin n → Fin 3, recordProb (tri c q) w * exp (runSumInt (ind 2) w) ≤
      exp (2 * (n * c)) := by
    rw [sum_exp_records]
    have e : tri c q 0 + tri c q 1 + tri c q 2 * exp 1 = 1 - c + c * exp 1 := by
      simp [tri]; ring
    have he : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
    have h4 : 1 - c + c * exp 1 ≤ exp (2 * c) := by
      have := add_one_le_exp (2 * c)
      nlinarith
    rw [e]
    calc _ ≤ exp (2 * c) ^ n := pow_le_pow_left₀ (by have := exp_pos 1; nlinarith) h4 n
      _ = _ := by rw [← exp_nat_mul]; ring_nf
  have htot : ∑ w : Fin n → Fin 3, recordProb (tri c q) w = 1 := by
    rw [sum_recordProb, sum_tri, one_pow]
  obtain ⟨-, hlow⟩ := median_ind hx 2
  have hcompl : 1 / 2 ≤ mass n (tri c q) {w | x 2 ≤ (runSumInt (ind 2) w : ℝ)} := by
    have g := mass_add_compl (n := n) (sum_tri c q)
      {w | (runSumInt (ind (2 : Fin 3)) w : ℝ) < x 2}
    have e : ({w | (runSumInt (ind (2 : Fin 3)) w : ℝ) < x 2}ᶜ : Set (Fin n → Fin 3)) =
        {w | x 2 ≤ (runSumInt (ind 2) w : ℝ)} := by
      ext w; simp
    rw [e] at g; linarith
  -- a Markov bound
  have markov : ∀ a b : ℝ, 0 ≤ a → (∀ w : Fin n → Fin 3, 0 ≤ exp (runSumInt (ind 2) w) - b) →
      (∀ w : Fin n → Fin 3, x 2 ≤ (runSumInt (ind 2) w : ℝ) →
        a ≤ exp (runSumInt (ind 2) w) - b) →
      a * mass n (tri c q) {w | x 2 ≤ (runSumInt (ind 2) w : ℝ)} ≤ exp (2 * (n * c)) - b := by
    intro a b ha hb hab
    have e : exp (2 * (n * c)) - b ≥ ∑ w : Fin n → Fin 3, recordProb (tri c q) w *
        (exp (runSumInt (ind 2) w) - b) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htot, one_mul]
      linarith
    refine le_trans ?_ e
    rw [mass, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hp := recordProb_nonneg h.nonneg w
    by_cases hw : w ∈ {w : Fin n → Fin 3 | x 2 ≤ (runSumInt (ind 2) w : ℝ)}
    · rw [Set.indicator_of_mem hw, mul_comm]
      exact mul_le_mul_of_nonneg_left (hab w hw) hp
    · rw [Set.indicator_of_notMem hw, mul_zero]
      exact mul_nonneg hp (hb w)
  have hN : ∀ w : Fin n → Fin 3, (0 : ℝ) ≤ (runSumInt (ind 2) w : ℝ) := fun w => by
    exact_mod_cast runSumInt_ind_nonneg 2 w
  refine ⟨?_, fun hlam => ?_⟩
  · have g := markov (x 2) 0 hx0 (fun w => by rw [sub_zero]; exact (exp_pos _).le) fun w hw => by
      have := add_one_le_exp ((runSumInt (ind 2) w : ℤ) : ℝ)
      linarith
    nlinarith
  · by_contra hne
    have hpos : 0 < x 2 := lt_of_le_of_ne hx0 (Ne.symm hne)
    have g := markov 1 1 zero_le_one
      (fun w => by have := add_one_le_exp ((runSumInt (ind 2) w : ℤ) : ℝ); linarith [hN w])
      fun w hw => by
        have a1 : 0 < runSumInt (ind 2) w := by exact_mod_cast hpos.trans_le hw
        have a2 : (1 : ℝ) ≤ (runSumInt (ind 2) w : ℝ) := by exact_mod_cast a1
        have := add_one_le_exp ((runSumInt (ind 2) w : ℤ) : ℝ)
        linarith
    have a1 := add_one_le_exp (-(2 * (n * c)))
    have a2 : exp (2 * (n * c)) * exp (-(2 * (n * c))) = 1 := by rw [← exp_add]; simp
    have a3 := exp_pos (2 * (n * c))
    nlinarith

/-- A median point makes the mean of the shifted sign function small, for every real `u`. -/
theorem mean_gaussSign_small {L : ℝ} (hL : 0 < L) : ∃ V D : ℝ, 1 ≤ V ∧ 0 < D ∧
    ∀ (n : ℕ) (c q : ℝ) (x : Fin 3 → ℝ), Sorted c q → 2 ≤ n → n * c ≤ L →
      V ≤ n * (q * (1 - q)) → IsMedianPoint n (tri c q) x → 0 ≤ x 2 → ∀ u : ℝ,
      |successMean c n fun s => gaussSign (u * (s - x 2))| ≤ D / √(n * (q * (1 - q))) := by
  obtain ⟨V₀, hV₀, hmed⟩ := median_near_mean
  set B : ℝ := 4 + L + 2 * exp (2 * L) with hB
  have hBpos : 0 < B := by positivity
  refine ⟨9 / 2 * V₀, 12 * (900 + L) + 6 + 3 * (2 * B), by linarith, by positivity,
    fun n c q x h hn hlam hV hx hx0 u => ?_⟩
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hW1 : 1 ≤ n * (q * (1 - q)) := by linarith
  set W := (n : ℝ) * (q * (1 - q)) with hW
  have hs : 0 < √W := sqrt_pos.mpr (by linarith)
  obtain ⟨hx2, -⟩ := median_third h hx hx0
  have hx2' : x 2 ≤ 2 * exp (2 * L) := hx2.trans (by gcongr)
  have hlam0 : 0 < n * c := by positivity
  have m1 : |n * ((1 - c) * q) - x 1| ≤ 3 := by
    obtain ⟨a1, a2⟩ := median_ind hx 1
    refine hmed 3 n (tri c q) 1 (x 1) h.nonneg (sum_tri c q) ?_ a1 a2
    change V₀ ≤ n * ((1 - c) * q * (1 - (1 - c) * q))
    have e1 : 1 / 3 ≤ 1 - (1 - c) * q := by nlinarith
    have e3 : 2 / 3 * (q * (1 - q)) ≤ (1 - c) * q := by nlinarith
    have hw0 : 0 ≤ q * (1 - q) := mul_nonneg h3.le (by linarith)
    have e2 : 2 / 3 * (q * (1 - q)) * (1 / 3) ≤ (1 - c) * q * (1 - (1 - c) * q) :=
      mul_le_mul e3 e1 (by norm_num) (mul_nonneg (by linarith) h3.le)
    have := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ n)
    calc V₀ ≤ W * (2 / 9) := by linarith
      _ = n * (2 / 3 * (q * (1 - q)) * (1 / 3)) := by rw [hW]; ring
      _ ≤ _ := this
  set r := round (u * √W + q) with hr
  set y := (1 : ℝ) * x 1 + r * x 2 with hy
  obtain ⟨g1, g2⟩ := small_expansion n c q r ⌊y⌋ h hn hW1
  obtain ⟨a1, a2⟩ := median_val h.nonneg hx 1 r
  simp only [Int.cast_one] at a1 a2
  have g3 := abs_sign_le_atom (n := n) (sum_tri c q) a1 a2
  set U := mass n (tri c q) {w | ⌊y⌋ < runSumInt (val 1 r) w} -
    mass n (tri c q) {w | runSumInt (val 1 r) w < ⌊y⌋} with hU
  have hpi := pi_pos
  have g4 : |2 * π * U| ≤ 12 / √W := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (mul_le_mul_of_nonneg_left g3 (by positivity)).trans g2
  have g5 : |successMean c n fun s => gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W)| ≤
      (12 * (900 + L) + 6) / √W := by
    have e1 : 24 * (900 + n * c) / √W ≤ 24 * (900 + L) / √W := by gcongr
    have e2 : (12 * (900 + L) + 6) / √W = (24 * (900 + L) / √W + 12 / √W) / 2 := by ring
    rw [e2]
    rw [abs_le] at g1 g4 ⊢
    constructor <;> linarith [g1.1, g1.2, g4.1, g4.2]
  -- compare the two arguments
  have hround : |u * √W + q - r| ≤ 1 := (abs_sub_round _).trans (by norm_num)
  have harg : ∀ s : ℕ, |u * (s - x 2) - (n * q + (r - q) * s - ⌊y⌋) / √W| ≤
      (B + (s + x 2)) / √W := by
    intro s
    have hfl1 := Int.floor_le y
    have hfl2 := Int.lt_floor_add_one y
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have e1 : u * (s - x 2) - (n * q + (r - q) * s - ⌊y⌋) / √W =
        ((u * √W + q - r) * (s - x 2) + (-(n * ((1 - c) * q) - x 1)) +
          (-(q * (n * c - x 2))) + (-(y - ⌊y⌋))) / √W := by
      rw [hy]; field_simp; ring
    rw [e1, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have b1 : |(u * √W + q - r) * (s - x 2)| ≤ s + x 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hround).trans ?_
      rw [abs_le]; constructor <;> linarith
    have b2 : |-(n * ((1 - c) * q) - x 1)| ≤ 3 := by rw [abs_neg]; exact m1
    have b3 : |-(q * (n * c - x 2))| ≤ L + 2 * exp (2 * L) := by
      rw [abs_neg, abs_mul, abs_of_pos h3]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
      rw [abs_le]; constructor <;> linarith [exp_pos (2 * L)]
    have b4 : |-(y - ⌊y⌋)| ≤ 1 := by rw [abs_neg, abs_le]; constructor <;> linarith
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _).trans ?_
    linarith
  have hc1 : c ≤ 1 := by linarith
  have hsq3 : √(2 * π) ≤ 3 := by
    rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_four]
  have hdiff : |successMean c n (fun s => gaussSign (u * (s - x 2))) -
      successMean c n fun s => gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W)| ≤
      3 * (2 * B) / √W := by
    have e1 : successMean c n (fun s => gaussSign (u * (s - x 2))) -
        successMean c n (fun s => gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W)) =
        successMean c n fun s => gaussSign (u * (s - x 2)) +
          (-1) * gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W) := by
      rw [successMean_add, successMean_mul]; ring
    rw [e1]
    refine (abs_successMean_le h1.le hc1 n _).trans ?_
    have e2 : ∀ s : ℕ, |gaussSign (u * (s - x 2)) +
        (-1) * gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W)| ≤
        3 / √W * ((s : ℝ) - (-(B + x 2))) := by
      intro s
      rw [neg_one_mul, ← sub_eq_add_neg]
      calc _ ≤ _ := abs_gaussSign_sub_le _ _
        _ ≤ 3 * ((B + (s + x 2)) / √W) :=
            mul_le_mul hsq3 (harg s) (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    refine (successMean_mono h1.le hc1 n e2).trans ?_
    rw [successMean_mul, successMean_sub_const]
    calc _ = 3 * (n * c + B + x 2) / √W := by ring
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ hs.le
        linarith
  have e : (12 * (900 + L) + 6 + 3 * (2 * B)) / √W =
      3 * (2 * B) / √W + (12 * (900 + L) + 6) / √W := by ring
  rw [e]
  have := abs_add_le (successMean c n (fun s => gaussSign (u * (s - x 2))) -
      successMean c n fun s => gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W))
    (successMean c n fun s => gaussSign ((n * q + (r - q) * s - ⌊y⌋) / √W))
  rw [sub_add_cancel] at this
  linarith

/-- The fifth absolute moment about the coordinate of a median point, used as an error bound. -/
theorem fifth_moment_le {c L y : ℝ} (h1 : 0 < c) (hc1 : c ≤ 1) (hn : 1 ≤ n) (hlam : n * c ≤ L)
    (hy0 : 0 ≤ y) (hy : y ≤ 2 * exp (2 * (n * c))) (hyz : n * c < 1 / 6 → y = 0) :
    successMean c n (fun s => |(s : ℝ) - y| ^ 5) ≤
      (6 * (240 * L * exp (2 * L) + (2 * exp (2 * L)) ^ 5) + 240 * exp (2 * L)) * (n * c) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam0 : 0 < n * c := by positivity
  have hfif := successMean_fifth_le h1.le hc1 n
  set lam := (n : ℝ) * c with hlamdef
  have hL : 0 < L := by linarith
  have hexp : exp (2 * lam) ≤ exp (2 * L) := exp_le_exp.mpr (by linarith)
  rcases lt_or_ge lam (1 / 6) with hl | hl
  · have hz := hyz hl
    have e5 : (fun s : ℕ => |(s : ℝ) - y| ^ 5) = fun s : ℕ => (s : ℝ) ^ 5 := by
      funext s; rw [hz, sub_zero, abs_of_nonneg (Nat.cast_nonneg s)]
    rw [e5]
    refine hfif.trans ?_
    have t : 0 ≤ 6 * (240 * L * exp (2 * L) + (2 * exp (2 * L)) ^ 5) * lam := by positivity
    calc 240 * lam * exp (2 * lam) ≤ 240 * lam * exp (2 * L) := by gcongr
      _ ≤ _ := by linarith
  · have hb : ∀ s : ℕ, |(s : ℝ) - y| ^ 5 ≤ (s : ℝ) ^ 5 + y ^ 5 := by
      intro s
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have p1 : 0 ≤ (s : ℝ) ^ 5 := by positivity
      have p2 : 0 ≤ y ^ 5 := by positivity
      rcases le_total (s : ℝ) y with hle | hle
      · have a1 : |(s : ℝ) - y| ≤ y := by rw [abs_le]; constructor <;> linarith
        have := pow_le_pow_left₀ (abs_nonneg _) a1 5
        linarith
      · have a1 : |(s : ℝ) - y| ≤ s := by rw [abs_le]; constructor <;> linarith
        have := pow_le_pow_left₀ (abs_nonneg _) a1 5
        linarith
    have g := successMean_mono h1.le hc1 n hb
    rw [successMean_add n (fun s => (s : ℝ) ^ 5) fun _ => y ^ 5, successMean_const] at g
    have g2 : y ^ 5 ≤ (2 * exp (2 * L)) ^ 5 := pow_le_pow_left₀ hy0 (by linarith) 5
    have g3 : 240 * lam * exp (2 * lam) ≤ 240 * L * exp (2 * L) := by gcongr
    have g4 : 240 * L * exp (2 * L) + (2 * exp (2 * L)) ^ 5 ≤
        (240 * L * exp (2 * L) + (2 * exp (2 * L)) ^ 5) * (6 * lam) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have g5 : 0 ≤ 240 * exp (2 * L) * lam := by positivity
    linarith

/-- The lower bound for the third moment. The median property alone is not enough for it, so the
hypotheses ask that `y` be `0` or close to the mean `n c`. -/
theorem third_moment_ge {c y : ℝ} (h1 : 0 < c) (h2 : c ≤ 1 / 3) (hyz : n * c < 1 / 6 → y = 0)
    (hm : 1 / 6 ≤ n * c → |n * c - y| ≤ 1 / 54) :
    n * c / 9 ≤ |successMean c n fun s => ((s : ℝ) - y) ^ 3| := by
  have hc1 : c ≤ 1 := by linarith
  refine le_trans ?_ (le_abs_self _)
  have hlam0 : 0 ≤ n * c := by positivity
  rcases lt_or_ge (n * c) (1 / 6) with hl | hl
  · have hz := hyz hl
    have g := successMean_mono h1.le hc1 n (F := fun s => (s : ℝ) - 0)
      (G := fun s => ((s : ℝ) - y) ^ 3) fun s => by
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · simp [hz]
        · have : (1 : ℝ) ≤ s := by exact_mod_cast hs0
          rw [hz, sub_zero]; exact le_self_pow₀ this (by norm_num)
    rw [successMean_sub_const, sub_zero] at g
    linarith
  · have b1 := hm hl
    rw [successMean_cube]
    set lam := (n : ℝ) * c
    set m := lam - y
    have b1' := abs_le.mp b1
    have b2 : 2 / 9 ≤ (1 - c) * (1 - 2 * c) := by nlinarith
    have b3 := mul_le_mul_of_nonneg_left b2 hlam0
    have b4 : -(lam / 18) ≤ 3 * m * (lam * (1 - c)) := by
      have p1 : 0 ≤ lam * (1 - c) := mul_nonneg hlam0 (by linarith)
      have p2 : lam * (1 - c) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith) hlam0
      have p3 := mul_le_mul_of_nonneg_right b1'.1 p1
      linarith
    have b5 : -(1 / 108 : ℝ) ≤ m ^ 3 := by
      have : |m ^ 3| ≤ (1 / 54) ^ 3 := by rw [abs_pow]; gcongr
      have := (abs_le.mp this).1
      norm_num at this ⊢
      linarith
    linarith

/-- The third order expansion in `v` of the mean of the shifted sign function. -/
theorem mean_gaussSign_expand {C₅ c : ℝ} (hcub : ∀ x : ℝ,
    |gaussSign x - √(2 * π) * (x - x ^ 3 / 6)| ≤ C₅ * |x| ^ 5) (h1 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ)
    (y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    |successMean c n (fun s => gaussSign (v * (s - y))) -
      √(2 * π) * (v * successMean c n (fun s => (s : ℝ) - y) -
        v ^ 3 / 6 * successMean c n fun s => ((s : ℝ) - y) ^ 3)| ≤
      C₅ * v ^ 5 * successMean c n fun s => |(s : ℝ) - y| ^ 5 := by
  set a := √(2 * π)
  have e5 : successMean c n (fun s => gaussSign (v * (s - y))) -
      a * (v * successMean c n (fun s => (s : ℝ) - y) -
        v ^ 3 / 6 * successMean c n fun s => ((s : ℝ) - y) ^ 3) = successMean c n fun s =>
        gaussSign (v * (s - y)) + ((-(a * v)) * ((s : ℝ) - y) +
          (a * (v ^ 3 / 6)) * ((s : ℝ) - y) ^ 3) := by
    rw [successMean_add n (fun s => gaussSign (v * (s - y)))
      (fun s => (-(a * v)) * ((s : ℝ) - y) + (a * (v ^ 3 / 6)) * ((s : ℝ) - y) ^ 3),
      successMean_add n (fun s => (-(a * v)) * ((s : ℝ) - y))
      (fun s => (a * (v ^ 3 / 6)) * ((s : ℝ) - y) ^ 3), successMean_mul, successMean_mul]
    ring
  rw [e5, ← successMean_mul]
  refine (abs_successMean_le h1 hc1 n _).trans (successMean_mono h1 hc1 n fun s => ?_)
  have := hcub (v * (s - y))
  rw [abs_mul v, abs_of_nonneg hv, mul_pow v |(s : ℝ) - y|] at this
  calc _ = |gaussSign (v * (s - y)) - a * (v * (s - y) - (v * (s - y)) ^ 3 / 6)| := by
        congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

/-- Two values of `u` separate the first and the third moment. -/
theorem moments_of_expansion {a C₅ u E1 E2 R m₁ m₃ m₅ X : ℝ} (ha : 1 ≤ a) (hC : 0 < C₅)
    (hu : 0 < u) (hX : m₅ ≤ X)
    (x1 : |E1 - a * (u * m₁ - u ^ 3 / 6 * m₃)| ≤ C₅ * u ^ 5 * m₅)
    (x2 : |E2 - a * (2 * u * m₁ - (2 * u) ^ 3 / 6 * m₃)| ≤ C₅ * (2 * u) ^ 5 * m₅)
    (y1 : |E1| ≤ R) (y2 : |E2| ≤ R) :
    u * |m₁| ≤ 9 * R + 40 * C₅ * u ^ 5 * X ∧ u ^ 3 * |m₃| ≤ 3 * R + 34 * C₅ * u ^ 5 * X := by
  have hle := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ C₅ * u ^ 5)
  obtain ⟨a1, a2⟩ := abs_le.mp x1
  obtain ⟨b1, b2⟩ := abs_le.mp x2
  obtain ⟨c1, c2⟩ := abs_le.mp y1
  obtain ⟨d1, d2⟩ := abs_le.mp y2
  constructor
  · have t1 : |a * (6 * u * m₁)| ≤ 9 * R + 40 * (C₅ * u ^ 5) * m₅ := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a), abs_of_pos (by linarith : 0 < 6 * u)]
      at t1
    have t2 : 0 ≤ u * |m₁| := by positivity
    have t3 := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 6 * (u * |m₁|))
    linarith
  · have t1 : |a * (u ^ 3 * m₃)| ≤ 3 * R + 34 * (C₅ * u ^ 5) * m₅ := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a), abs_of_pos (by positivity : 0 < u ^ 3)]
      at t1
    have t3 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ u ^ 3 * |m₃|)
    linarith

/-- With at most `L` expected wins of the rarest horse, a median point bounds the horizon. -/
theorem median_small {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (c q : ℝ) (x : Fin 3 → ℝ), Sorted c q → 1 ≤ n → n * c ≤ L →
      IsMedianPoint n (tri c q) x → 0 ≤ x 2 → n * q * (n * c) ^ 2 ≤ C := by
  obtain ⟨V, D, hV, hD, hsmall⟩ := mean_gaussSign_small hL
  obtain ⟨C₅, hC₅, hcub⟩ := gaussSign_cubic
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
    A = 6 * (240 * L * exp (2 * L) + (2 * exp (2 * L)) ^ 5) + 240 * exp (2 * L) := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 34 * C₅ * A + 40 * C₅ * A * L + 1 := ⟨_, rfl⟩
  have hP2 := mul_pos hC₅ hApos
  have hP3 := mul_pos hP2 hL
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (108 * P) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hPu : P * u = 1 / 108 := by rw [hu]; field_simp
  have hu1 : u ≤ 1 := by nlinarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = max V ((972 * D / u) ^ 2) + 2 := ⟨_, rfl⟩
  have hS1 := le_max_left V ((972 * D / u) ^ 2)
  have hS2 := le_max_right V ((972 * D / u) ^ 2)
  have hSpos : 0 < S := by linarith
  refine ⟨2 * (S * L ^ 2) + 2 * (54 * D / u ^ 3) ^ 2, by positivity,
    fun n c q x h hn hlam hx hx0 => ?_⟩
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam0 : 0 < n * c := by positivity
  have hsm := hsmall n c q x h
  obtain ⟨hx2, hx2z⟩ := median_third h hx hx0
  have hm5A := fifth_moment_le h1 (by linarith) hn hlam hx0 hx2 hx2z
  rw [← hA] at hm5A
  have third := third_moment_ge (n := n) h1 h2 hx2z
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = n * (q * (1 - q)) := ⟨_, rfl⟩
  rw [← hW] at hsm
  have hW0 : 0 < W := by rw [hW]; exact mul_pos (by linarith) (mul_pos h3 (by linarith))
  have hnq : n * q ≤ 2 * W := by
    have : (n : ℝ) * q * (1 / 2) ≤ n * q * (1 - q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hW]; linarith
  have hWn : W ≤ n := by
    have : (n : ℝ) * (q * (1 - q)) ≤ n * 1 := by gcongr; nlinarith
    linarith
  have hfirst := mul_le_mul_of_nonneg_right hnq (sq_nonneg (n * c : ℝ))
  refine hfirst.trans ?_
  rcases lt_or_ge W S with hWS | hWS
  · have : W * (n * c) ^ 2 ≤ S * L ^ 2 := by gcongr
    have : 0 ≤ 2 * (54 * D / u ^ 3) ^ 2 := by positivity
    linarith
  have hn2 : 2 ≤ n := by
    have a2 : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast a2
  have hm := hsm hn2 hlam (by linarith) hx hx0
  have hs : 0 < √W := sqrt_pos.mpr hW0
  have hsu : 972 * D / u ≤ √W := le_sqrt_of_sq_le (by linarith)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = D / √W := ⟨_, rfl⟩
  have hRs : R * √W = D := by rw [hR]; field_simp
  rw [← hR] at hm
  have ha1 : 1 ≤ √(2 * π) := by rw [one_le_sqrt]; linarith [pi_gt_three]
  obtain ⟨q1, q3⟩ := moments_of_expansion ha1 hC₅ hu0 hm5A
    (mean_gaussSign_expand hcub h1.le (by linarith) n (x 2) hu0.le)
    (mean_gaussSign_expand hcub h1.le (by linarith) n (x 2) (by linarith : 0 ≤ 2 * u))
    (hm u) (hm (2 * u))
  rw [successMean_sub_const] at q1
  obtain ⟨lam, hl⟩ : ∃ lam : ℝ, lam = n * c := ⟨_, rfl⟩
  rw [← hl] at q1 q3 third hlam hlam0 ⊢
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu4 : u ^ 4 ≤ u := by
    calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ ≤ 1 * u := mul_le_mul (by linarith) hu2 (by positivity) (by norm_num)
      _ = u := one_mul u
  have k1 : 34 * C₅ * A * u ^ 2 ≤ 1 / 18 := by
    have : 34 * C₅ * A * u ^ 2 ≤ P * u :=
      mul_le_mul (by linarith) hu2 (by positivity) (by linarith)
    linarith
  have k2 : 40 * C₅ * A * L * u ^ 4 ≤ 1 / 108 := by
    have : 40 * C₅ * A * L * u ^ 4 ≤ P * u :=
      mul_le_mul (by linarith) hu4 (by positivity) (by linarith)
    linarith
  have hbig := third fun _ => by
    have t2 : 40 * C₅ * u ^ 5 * (A * lam) ≤ u * (1 / 108) := by
      calc _ ≤ 40 * C₅ * u ^ 5 * (A * L) := by gcongr
        _ = u * (40 * C₅ * A * L * u ^ 4) := by ring
        _ ≤ _ := by gcongr
    have t3 : 9 * R ≤ u * (1 / 108) := by
      rw [hR, ← mul_div_assoc, div_le_iff₀ hs]
      rw [div_le_iff₀ hu0] at hsu
      linarith
    exact le_of_mul_le_mul_left (by linarith) hu0
  have hfin : lam * √W ≤ 54 * D / u ^ 3 := by
    have hu3 : 0 < u ^ 3 := by positivity
    have t1 := mul_le_mul_of_nonneg_left hbig hu3.le
    have t2 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ u ^ 3 * lam)
    have t3 : 34 * C₅ * u ^ 5 * (A * lam) = 34 * C₅ * A * u ^ 2 * (u ^ 3 * lam) := by ring
    have t4 : u ^ 3 * lam ≤ 54 * R := by linarith
    have t5 := mul_le_mul_of_nonneg_right t4 hs.le
    rw [le_div_iff₀ hu3]
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hfin 2
  rw [mul_pow, sq_sqrt hW0.le] at hsq
  have : 0 ≤ S * L ^ 2 := by positivity
  linarith

end HorizonLawUndefeatedHorseRaceBets
