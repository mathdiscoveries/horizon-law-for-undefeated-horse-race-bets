/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Triple
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Prime.Int

/-!
# Three horses when the rarest one wins often

The three probabilities are positive and in decreasing order (`Sorted c q`). Fix a prime `j ≥ 500`
and put `T = j √(q (1 - q) / c)`. Suppose that the expected number `n c` of wins of the rarest horse
is large, depending on `j`, and that a median point exists. For every integer `k` that `j` does not
divide, with `|k - j q| ≤ 2.1 T`, the sign expansion of the functional `j N_2 + k N_3` shows that an
affine function of `k - j q` is within `3 / 2 + T / 100` of a cubic form divided by a quadratic
form. Four such values of `k` give a contradiction. This replaces the third angular harmonic of
Section 4 of the written proof.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {n : ℕ}

/-- The length `T = j √(q (1 - q) / c)`, the natural unit for `K = k - j q`. -/
def unitLen (c q : ℝ) (j : ℕ) : ℝ := j * √(q * (1 - q) / c)

section

variable {c q : ℝ}

theorem unitLen_facts (h : Sorted c q) {j : ℕ} (hj : 0 < j) :
    0 < unitLen c q j ∧ c * unitLen c q j ^ 2 = q * (1 - q) * (j : ℝ) ^ 2 ∧
      (j : ℝ) ^ 2 ≤ 2 * unitLen c q j ^ 2 := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have h5 := h.c_le_second
  have hq : 0 < q * (1 - q) := mul_pos h3 (by linarith)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hsq : √(q * (1 - q) / c) ^ 2 = q * (1 - q) / c := sq_sqrt (by positivity)
  have hhalf : 1 / 2 ≤ q * (1 - q) / c := by
    rw [le_div_iff₀ h1]
    nlinarith
  refine ⟨by unfold unitLen; positivity, ?_, ?_⟩
  · rw [unitLen, mul_pow, hsq]; field_simp
  · rw [unitLen, mul_pow, hsq]
    nlinarith [sq_nonneg (j : ℝ)]

/-- Away from the origin a multiple of `2 π` is missed by one of the two arguments. This is where
`j` prime and `j ∤ k` are used. -/
theorem cos_far {j : ℕ} (hj : j.Prime) {k : ℤ} (hk : ¬ (j : ℤ) ∣ k) {t : ℝ} (ht : |t| ≤ π)
    (hjt : π < |(j : ℝ) * t|) :
    (k ≠ 0 ∧ 9 / (8 * (k : ℝ) ^ 2) ≤ 1 - cos (j * t)) ∨
      9 / (8 * (j : ℝ) ^ 2) ≤ 1 - cos (k * t) := by
  have hpi := pi_pos
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj.two_le
  have hrem : ∀ x : ℝ, |x - 2 * π * round (x / (2 * π))| ≤ π ∧
      (x - 2 * π * round (x / (2 * π))) ^ 2 / 8 ≤ 1 - cos x := by
    intro x
    have h1 : |x - 2 * π * round (x / (2 * π))| ≤ π := by
      have h2 := abs_sub_round (x / (2 * π))
      have h3 : x - 2 * π * round (x / (2 * π)) = 2 * π * (x / (2 * π) - round (x / (2 * π))) := by
        field_simp
      rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      nlinarith
    refine ⟨h1, ?_⟩
    have h2 := one_sub_cos_ge h1
    have h3 : cos (x - 2 * π * round (x / (2 * π))) = cos x := by
      rw [show 2 * π * (round (x / (2 * π)) : ℝ) = (round (x / (2 * π)) : ℝ) * (2 * π) by ring]
      exact cos_sub_int_mul_two_pi x _
    rwa [h3] at h2
  set a := round ((j : ℝ) * t / (2 * π)) with ha
  set b := round ((k : ℝ) * t / (2 * π)) with hb
  obtain ⟨r1, s1⟩ := hrem ((j : ℝ) * t)
  obtain ⟨r2, s2⟩ := hrem ((k : ℝ) * t)
  rw [← ha] at r1 s1
  rw [← hb] at r2 s2
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at r1
    simp only [Int.cast_zero, mul_zero, sub_zero] at r1
    linarith
  have halt : |(a : ℝ)| < j := by
    have h1 : |2 * π * (a : ℝ)| ≤ π + j * π := by
      have h2 : 2 * π * (a : ℝ) = (j : ℝ) * t - ((j : ℝ) * t - 2 * π * a) := by ring
      rw [h2]
      refine (abs_sub _ _).trans ?_
      have h3 : |(j : ℝ) * t| ≤ j * π := by
        rw [abs_mul, Nat.abs_cast]; gcongr
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
    by_contra hcon
    have h4 : 2 * π * (j : ℝ) ≤ 2 * π * |(a : ℝ)| :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) (by positivity)
    nlinarith
  have hja : ¬ (j : ℤ) ∣ a := by
    intro hdvd
    have h1 := Int.le_of_dvd (abs_pos.mpr ha0) ((dvd_abs _ _).mpr hdvd)
    have h2 : (j : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast h1
    linarith
  have hne : k * a - j * b ≠ 0 := by
    intro h0
    have h1 : (j : ℤ) ∣ k * a := ⟨b, by linarith⟩
    rcases (Nat.prime_iff_prime_int.mp hj).dvd_or_dvd h1 with h2 | h2
    · exact hk h2
    · exact hja h2
  have hone : (1 : ℝ) ≤ |(k : ℝ) * a - j * b| := by exact_mod_cast Int.one_le_abs hne
  set e1 := (j : ℝ) * t - 2 * π * a with he1
  set e2 := (k : ℝ) * t - 2 * π * b with he2
  have hcomb : 2 * π ≤ |(k : ℝ)| * |e1| + j * |e2| := by
    have h1 : (k : ℝ) * e1 - j * e2 = -(2 * π * ((k : ℝ) * a - j * b)) := by
      rw [he1, he2]; ring
    have h2 : 2 * π ≤ |(k : ℝ) * e1 - j * e2| := by
      rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      nlinarith
    refine h2.trans ((abs_sub _ _).trans (le_of_eq ?_))
    rw [abs_mul, abs_mul, Nat.abs_cast]
  have hpi3 : 3 ≤ π := pi_gt_three.le
  have hfin : ∀ y e : ℝ, 0 < y → π ≤ y * |e| → 9 / (8 * y ^ 2) ≤ e ^ 2 / 8 := by
    intro y e hy h1
    have h2 : 9 ≤ (y * |e|) ^ 2 := by nlinarith
    rw [mul_pow, sq_abs] at h2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases hcase : π ≤ |(k : ℝ)| * |e1|
  · left
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hcase
      linarith
    have hkR : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk0)
    refine ⟨hk0, le_trans ?_ s1⟩
    have := hfin _ _ hkR hcase
    rwa [sq_abs] at this
  · right
    exact (hfin _ _ (by linarith) (by linarith)).trans s2

/-- The bound on the characteristic function that the expansion needs. -/
theorem tailBound_tri (h : Sorted c q) {j : ℕ} (hj : j.Prime) {k : ℤ} (hk : ¬ (j : ℤ) ∣ k)
    (hn : 1 ≤ n) (hK : |(k : ℝ) - j * q| ≤ 21 / 10 * unitLen c q j) (B : ℝ) :
    TailBound n (tri c q) (val j k) (n * triVar c q j (k - j * q)) B
      (36 * (j : ℝ) ^ 3 / (n * c)) := by
  intro t _ ht
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have hjpos := hj.pos
  have hjR : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u1, u2, u3⟩ := unitLen_facts h hjpos
  set L := unitLen c q j with hL
  have hb : 0 < (1 - c) * q := mul_pos (by linarith) h3
  have hq1 : 0 < q * (1 - q) := mul_pos h3 (by linarith)
  have c1 : 0 ≤ 1 - cos (j * t) := by linarith [cos_le_one (j * t)]
  have c2 : 0 ≤ 1 - cos (k * t) := by linarith [cos_le_one (k * t)]
  have hK2 : ((k : ℝ) - j * q) ^ 2 ≤ 441 / 100 * L ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hK 2
    rw [sq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hbase : ‖charSum (tri c q) (val j k) t‖ ^ n ≤
      exp (-(n * ((1 - c) * q * (1 - cos (j * t)) + c * (1 - cos (k * t))) / 3)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_charSum_tri_le h j k t) n).trans (le_of_eq ?_)
    rw [← exp_nat_mul, Int.cast_natCast]; ring_nf
  have herr0 : 0 ≤ 36 * (j : ℝ) ^ 3 / (n * c) * |t| := by positivity
  by_cases hjt : |(j : ℝ) * t| ≤ π
  · -- the central region
    have hcos := one_sub_cos_ge hjt
    have hvar : triVar c q j (k - j * q) ≤ 541 / 100 * ((1 - c) * q * (j : ℝ) ^ 2) := by
      have m1 : c * (1 - c) * ((k : ℝ) - j * q) ^ 2 ≤ (1 - c) * (441 / 100) * (c * L ^ 2) := by
        have := mul_le_mul_of_nonneg_left hK2 (mul_nonneg h1.le (by linarith : 0 ≤ 1 - c))
        linarith
      rw [u2] at m1
      have m2 : (1 - c) * (q * (1 - q)) * (j : ℝ) ^ 2 ≤ (1 - c) * q * (j : ℝ) ^ 2 := by
        have : q * (1 - q) ≤ q := by nlinarith
        have h5 : (1 - c) * (q * (1 - q)) ≤ (1 - c) * q :=
          mul_le_mul_of_nonneg_left this (by linarith)
        exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      rw [triVar]
      linarith
    refine hbase.trans (le_trans (exp_le_exp.mpr ?_) (le_add_of_nonneg_right herr0))
    have m3 : (n : ℝ) * triVar c q j (k - j * q) * t ^ 2 ≤
        n * (541 / 100 * ((1 - c) * q * (j : ℝ) ^ 2)) * t ^ 2 := by gcongr
    have m4 : (n : ℝ) * ((1 - c) * q * (((j : ℝ) * t) ^ 2 / 8)) ≤
        n * ((1 - c) * q * (1 - cos (j * t))) := by gcongr
    have m5 : 0 ≤ (n : ℝ) * (c * (1 - cos (k * t))) := by positivity
    have m6 : 0 ≤ (n : ℝ) * ((1 - c) * q * (j : ℝ) ^ 2) * t ^ 2 := by positivity
    nlinarith
  · -- the outer region
    have hjt' := not_le.mp hjt
    have hkey : c / (12 * (j : ℝ) ^ 2) ≤
        (1 - c) * q * (1 - cos (j * t)) + c * (1 - cos (k * t)) := by
      rcases cos_far hj hk ht hjt' with ⟨hk0, hfar⟩ | hfar
      · have hk2 : (k : ℝ) ^ 2 ≤ 9 * L ^ 2 := by
          have hkle : |(k : ℝ)| ≤ 3 * L := by
            have e1 : (k : ℝ) = (k - j * q) + j * q := by ring
            have e2 : (j : ℝ) * q ≤ 9 / 10 * L := by
              have e3 : (j : ℝ) ≤ 3 / 2 * L := by
                refine le_of_sq_le_sq ?_ (by positivity)
                nlinarith [sq_nonneg L]
              nlinarith
            rw [e1]
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * q)]
            linarith
          have := pow_le_pow_left₀ (abs_nonneg _) hkle 2
          rw [sq_abs] at this
          linarith
        have hk2pos : 0 < (k : ℝ) ^ 2 := by
          have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
          positivity
        have e4 : c / (12 * (j : ℝ) ^ 2) ≤ (1 - c) * q * (9 / (8 * (k : ℝ) ^ 2)) := by
          have e5 : 9 / (8 * (9 * L ^ 2)) ≤ 9 / (8 * (k : ℝ) ^ 2) := by gcongr
          have e6 : c / (12 * (j : ℝ) ^ 2) ≤ (1 - c) * q * (9 / (8 * (9 * L ^ 2))) := by
            rw [show (1 - c) * q * (9 / (8 * (9 * L ^ 2))) = (1 - c) * q / (8 * L ^ 2) by
              field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
            calc c * (8 * L ^ 2) = 8 * (c * L ^ 2) := by ring
              _ = 8 * (q * (1 - q) * (j : ℝ) ^ 2) := by rw [u2]
              _ ≤ 8 * (q * 1 * (j : ℝ) ^ 2) := by gcongr; linarith
              _ ≤ (1 - c) * 12 * (q * (j : ℝ) ^ 2) := by
                  have : 0 ≤ q * (j : ℝ) ^ 2 := by positivity
                  nlinarith
              _ = _ := by ring
          exact e6.trans (mul_le_mul_of_nonneg_left e5 hb.le)
        have e7 := mul_le_mul_of_nonneg_left hfar hb.le
        have e8 := mul_nonneg h1.le c2
        linarith
      · have e7 := mul_le_mul_of_nonneg_left hfar h1.le
        have e8 := mul_nonneg hb.le c1
        have e9 : c / (12 * (j : ℝ) ^ 2) ≤ c * (9 / (8 * (j : ℝ) ^ 2)) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ c * (j : ℝ) ^ 2 := by positivity
          linarith
        linarith
    have hexp : exp (-(n * ((1 - c) * q * (1 - cos (j * t)) + c * (1 - cos (k * t))) / 3)) ≤
        36 * (j : ℝ) ^ 2 / (n * c) := by
      set y := (n : ℝ) * c / (36 * (j : ℝ) ^ 2) with hy
      have hypos : 0 < y := by positivity
      have m1 : y ≤ n * ((1 - c) * q * (1 - cos (j * t)) + c * (1 - cos (k * t))) / 3 := by
        have := mul_le_mul_of_nonneg_left hkey hnR.le
        calc y = n * (c / (12 * (j : ℝ) ^ 2)) / 3 := by rw [hy]; field_simp; norm_num
          _ ≤ _ := by linarith
      calc _ ≤ exp (-y) := exp_le_exp.mpr (by linarith)
        _ ≤ 1 / y := by
            rw [exp_neg, ← one_div]
            exact one_div_le_one_div_of_le hypos (by linarith [add_one_le_exp y])
        _ = _ := by rw [hy]; field_simp
    have ht1 : 1 ≤ (j : ℝ) * |t| := by
      rw [abs_mul, Nat.abs_cast] at hjt'
      linarith [pi_gt_three]
    refine hbase.trans (hexp.trans ?_)
    calc 36 * (j : ℝ) ^ 2 / (n * c) ≤ 36 * (j : ℝ) ^ 2 / (n * c) * (j * |t|) :=
          le_mul_of_one_le_right (by positivity) ht1
      _ = 36 * (j : ℝ) ^ 3 / (n * c) * |t| := by ring
      _ ≤ _ := le_add_of_nonneg_left (exp_pos _).le

/-! ## One direction -/

/-- One of two bounded functions of `K` that remain after a linear part is removed from the
quotient of the third moment and the variance (`third_div_var`). -/
def rho (L K : ℝ) : ℝ := L ^ 2 * K / (K ^ 2 + L ^ 2)

/-- The other bounded function of `K` in `third_div_var`. -/
def chi (L K : ℝ) : ℝ := L ^ 2 / (K ^ 2 + L ^ 2)

theorem third_div_var (h : Sorted c q) {j : ℕ} (hj : 0 < j) (K : ℝ) :
    triThird c q j K / (6 * triVar c q j K) = (1 - 2 * c) / 6 * K -
      (1 + c) / 6 * rho (unitLen c q j) K + (1 - 2 * q) / 6 * (j * chi (unitLen c q j) K) := by
  have h1 := h.c_pos
  have h2 := h.c_le
  obtain ⟨u1, u2, u3⟩ := unitLen_facts h hj
  set L := unitLen c q j with hL
  have hD : 0 < K ^ 2 + L ^ 2 := by positivity
  have hV : triVar c q j K = c * (1 - c) * (K ^ 2 + L ^ 2) := by
    rw [triVar]; linear_combination -(1 - c) * u2
  have hT : triThird c q j K = c * (1 - c) * ((1 - 2 * c) * K ^ 3 - 3 * c * K * L ^ 2 +
      (1 - 2 * q) * j * L ^ 2) := by
    rw [triThird]
    linear_combination (3 * c * (1 - c) * K - (1 - c) * (1 - 2 * q) * j) * u2
  have hc1 : 0 < 1 - c := by linarith
  rw [hV, hT, rho, chi]
  field_simp
  ring

theorem rho_lipschitz {L : ℝ} (hL : 0 < L) (x y : ℝ) : |rho L x - rho L y| ≤ |x - y| := by
  have hx : 0 < x ^ 2 + L ^ 2 := by positivity
  have hy : 0 < y ^ 2 + L ^ 2 := by positivity
  have h1 : rho L x - rho L y =
      (x - y) * (L ^ 2 * (L ^ 2 - x * y) / ((x ^ 2 + L ^ 2) * (y ^ 2 + L ^ 2))) := by
    rw [rho, rho]; field_simp; ring
  rw [h1, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_div, abs_of_pos (mul_pos hx hy), div_le_one (mul_pos hx hy), abs_le]
  constructor <;> nlinarith [sq_nonneg (x * y), sq_nonneg (L * (x + y)), sq_nonneg (L * (x - y)),
    sq_nonneg (L * x), sq_nonneg (L * y)]

theorem chi_lipschitz {L : ℝ} (hL : 0 < L) (x y : ℝ) : L * |chi L x - chi L y| ≤ |x - y| := by
  have hx : 0 < x ^ 2 + L ^ 2 := by positivity
  have hy : 0 < y ^ 2 + L ^ 2 := by positivity
  have h1 : L * (chi L x - chi L y) =
      (x - y) * (-(L ^ 3 * (x + y)) / ((x ^ 2 + L ^ 2) * (y ^ 2 + L ^ 2))) := by
    rw [chi, chi]; field_simp; ring
  rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, h1, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_div, abs_of_pos (mul_pos hx hy), div_le_one (mul_pos hx hy), abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < L ^ 3)]
  have h2 : L * |x + y| ≤ x ^ 2 + y ^ 2 + L ^ 2 := by
    rcases abs_cases (x + y) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;>
      nlinarith [sq_nonneg (L - x - y), sq_nonneg (L + x + y), sq_nonneg (x - y)]
  calc L ^ 3 * |x + y| = L ^ 2 * (L * |x + y|) := by ring
    _ ≤ L ^ 2 * (x ^ 2 + y ^ 2 + L ^ 2) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (x * y)]

set_option maxHeartbeats 1000000 in
/-- The expansion in the direction `(j, k)`, applied to a median point. -/
theorem direction_bound {j : ℕ} (hj : j.Prime) : ∃ Λ : ℝ, 54 ≤ Λ ∧ ∀ (n : ℕ) (c q : ℝ)
    (x : Fin 3 → ℝ) (k : ℤ), Sorted c q → 1 ≤ n → Λ ≤ n * c → IsMedianPoint n (tri c q) x →
    ¬ (j : ℤ) ∣ k → |(k : ℝ) - j * q| ≤ 21 / 10 * unitLen c q j →
    |n * c - x 2| ≤ 3 ∧ |j * (n * q - x 1 - q * x 2) + (k - j * q) * (n * c - x 2) -
      triThird c q j (k - j * q) / (6 * triVar c q j (k - j * q))| ≤
        3 / 2 + unitLen c q j / 100 := by
  obtain ⟨V₀, hV₀, hmed⟩ := median_near_mean
  obtain ⟨C, hC, hexp⟩ := uniform_expansion
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj.two_le
  have hjpos : (0 : ℝ) < j := by linarith
  set D : ℝ := C * (27 * 54 + 36 * (j : ℝ) ^ 3) with hD
  have hDpos : 0 < D := by positivity
  refine ⟨max (max 54 (3 * V₀)) ((600 * D) ^ 2), (le_max_left _ _).trans (le_max_left _ _),
    fun n c q x k h hn hlam hx hk hK => ?_⟩
  have l1 : 54 ≤ n * c := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have l2 : 3 * V₀ ≤ n * c := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have l3 : (600 * D) ^ 2 ≤ n * c := (le_max_right _ _).trans hlam
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have h5 := h.c_le_second
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u1, u2, u3⟩ := unitLen_facts h hj.pos
  set L := unitLen c q j with hL
  set K := (k : ℝ) - j * q with hKdef
  set lam := (n : ℝ) * c with hlamdef
  have hlampos : 0 < lam := by linarith
  have hjL : (j : ℝ) ≤ 3 / 2 * L := le_of_sq_le_sq (by nlinarith [sq_nonneg L]) (by positivity)
  have hL1 : 4 / 3 ≤ L := by linarith
  -- medians near means
  have m2 : |lam - x 2| ≤ 3 := by
    obtain ⟨a1, a2⟩ := median_ind hx 2
    refine hmed 3 n (tri c q) 2 (x 2) h.nonneg (sum_tri c q) ?_ a1 a2
    change V₀ ≤ n * (c * (1 - c))
    have : lam * (2 / 3) ≤ lam * (1 - c) := mul_le_mul_of_nonneg_left (by linarith) hlampos.le
    calc V₀ ≤ lam * (2 / 3) := by linarith
      _ ≤ lam * (1 - c) := this
      _ = _ := by rw [hlamdef]; ring
  have m1 : |n * ((1 - c) * q) - x 1| ≤ 3 := by
    obtain ⟨a1, a2⟩ := median_ind hx 1
    refine hmed 3 n (tri c q) 1 (x 1) h.nonneg (sum_tri c q) ?_ a1 a2
    change V₀ ≤ n * ((1 - c) * q * (1 - (1 - c) * q))
    have e1 : 1 / 3 ≤ 1 - (1 - c) * q := by nlinarith
    have e2 : c * (1 / 3) ≤ (1 - c) * q * (1 - (1 - c) * q) :=
      mul_le_mul h5 e1 (by norm_num) (h1.le.trans h5)
    have := mul_le_mul_of_nonneg_left e2 hnR.le
    calc V₀ ≤ lam * (1 / 3) := by linarith
      _ = n * (c * (1 / 3)) := by rw [hlamdef]; ring
      _ ≤ _ := this
  refine ⟨m2, ?_⟩
  -- the variance
  have hvar : triVar c q j K = c * (1 - c) * (K ^ 2 + L ^ 2) := by
    rw [triVar]; linear_combination -(1 - c) * u2
  have hK2 : K ^ 2 ≤ 441 / 100 * L ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hK 2
    rw [sq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hc1 : 2 / 3 ≤ 1 - c := by linarith
  have hVlow : 2 / 3 * lam * L ^ 2 ≤ n * triVar c q j K := by
    rw [hvar]
    have e1 : 2 / 3 * L ^ 2 ≤ (1 - c) * (K ^ 2 + L ^ 2) :=
      mul_le_mul hc1 (by nlinarith [sq_nonneg K]) (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left e1 hlampos.le
    calc _ = lam * (2 / 3 * L ^ 2) := by ring
      _ ≤ _ := this
      _ = _ := by rw [hlamdef]; ring
  have hVup : n * triVar c q j K ≤ 541 / 100 * lam * L ^ 2 := by
    rw [hvar]
    have e1 : (1 - c) * (K ^ 2 + L ^ 2) ≤ 1 * (541 / 100 * L ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_left e1 hlampos.le
    calc _ = lam * ((1 - c) * (K ^ 2 + L ^ 2)) := by rw [hlamdef]; ring
      _ ≤ _ := this
      _ = _ := by ring
  set V := (n : ℝ) * triVar c q j K with hVdef
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hvpos : 0 < triVar c q j K := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hnR.le (not_lt.mp hcon)
    linarith
  -- the step law with the weaker bound
  have hstep : StepLaw (tri c q) (val j k) (j * q + c * K) (triVar c q j K)
      (triThird c q j K) (6 * L) := by
    have h0 := stepLaw_tri h j k
    simp only [Int.cast_natCast] at h0
    refine ⟨h0.nonneg, h0.sum_eq, h0.mean_eq, h0.var_eq, h0.third_eq, fun i =>
      (h0.bound i).trans ?_⟩
    rw [Nat.abs_cast]
    have e1 : (k : ℝ) = K + j * q := by rw [hKdef]; ring
    have e2 : |(k : ℝ)| ≤ |K| + j * q := by
      rw [e1]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * q)]
    have e3 : (j : ℝ) * q ≤ j * (1 / 2) := by gcongr
    linarith
  set y := (j : ℝ) * x 1 + k * x 2 with hy
  have hfl1 := Int.floor_le y
  have hfl2 := Int.lt_floor_add_one y
  have hdelta : n * (j * q + c * K) - ⌊y⌋ =
      j * (n * q - x 1 - q * x 2) + K * (lam - x 2) + (y - ⌊y⌋) := by
    rw [hy, hKdef, hlamdef]; ring
  have hbeta : |n * q - x 1 - q * x 2| ≤ 9 / 2 := by
    have e1 : n * q - x 1 - q * x 2 = (n * ((1 - c) * q) - x 1) + q * (lam - x 2) := by
      rw [hlamdef]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos h3]
    have : q * |lam - x 2| ≤ 1 / 2 * 3 := mul_le_mul h4 m2 (abs_nonneg _) (by norm_num)
    linarith
  have hG : |n * (j * q + c * K) - ⌊y⌋| ≤ 3 * (6 * L) := by
    rw [hdelta]
    refine (abs_add_le _ _).trans ?_
    have e1 : |y - ⌊y⌋| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have e2 : |(j : ℝ) * (n * q - x 1 - q * x 2)| ≤ 3 / 2 * L * (9 / 2) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hjL hbeta (abs_nonneg _) (by positivity)
    have e3 : |K * (lam - x 2)| ≤ 21 / 10 * L * 3 := by
      rw [abs_mul]
      exact mul_le_mul hK m2 (abs_nonneg _) (by positivity)
    have e4 := abs_add_le ((j : ℝ) * (n * q - x 1 - q * x 2)) (K * (lam - x 2))
    linarith
  obtain ⟨r1, r2⟩ := hexp 3 n (tri c q) (val j k) ⌊y⌋ (j * q + c * K) (triVar c q j K)
    (triThird c q j K) (6 * L) 3 (36 * (j : ℝ) ^ 3 / lam) hstep hn (by linarith)
    (by
      calc (6 * L) ^ 2 = 36 * L ^ 2 := by ring
        _ ≤ 2 / 3 * lam * L ^ 2 := by gcongr; linarith
        _ ≤ V := hVlow) (by norm_num) hG (by positivity)
    (tailBound_tri h hj hk hn hK (6 * L))
  obtain ⟨a1, a2⟩ := median_val h.nonneg hx j k
  simp only [Int.cast_natCast] at a1 a2
  have r3 := abs_sign_le_atom (n := n) (sum_tri c q) a1 a2
  rw [← hVdef] at r1 r2
  set err := C * (3 ^ 3 * ((6 * L) ^ 2 / V) + 36 * (j : ℝ) ^ 3 / lam) with herr
  have herr1 : err ≤ D / lam := by
    have e1 : (6 * L) ^ 2 / V ≤ 54 / lam := by
      rw [div_le_div_iff₀ hVpos hlampos]
      nlinarith
    calc err ≤ C * (3 ^ 3 * (54 / lam) + 36 * (j : ℝ) ^ 3 / lam) := by rw [herr]; gcongr
      _ = D / lam := by rw [hD]; field_simp; ring
  have hpk := peak_pos hVpos
  have hthird : n * triThird c q j K / (6 * V) = triThird c q j K / (6 * triVar c q j K) := by
    rw [hVdef]; field_simp
  rw [hthird] at r1
  set Z := triThird c q j K / (6 * triVar c q j K) with hZ
  -- the error in units of the peak
  have hsqrt : √(2 * π * V) ≤ 6 * √lam * L := by
    rw [show 6 * √lam * L = √((6 * √lam * L) ^ 2) from (sqrt_sq (by positivity)).symm]
    apply sqrt_le_sqrt
    rw [mul_pow, mul_pow, sq_sqrt hlampos.le]
    have hpi := pi_lt_d2
    have e0 : 0 ≤ lam * L ^ 2 := by positivity
    have e1 : 2 * π * V ≤ 2 * (315 / 100) * (541 / 100 * lam * L ^ 2) :=
      mul_le_mul (by linarith) hVup hVpos.le (by norm_num)
    linarith
  have hbig : 600 * D ≤ √lam := le_sqrt_of_sq_le l3
  have herr2 : err ≤ peak V * (L / 100) := by
    have e1 : err * √(2 * π * V) ≤ L / 100 := by
      have hslam : 0 < √lam := sqrt_pos.mpr hlampos
      calc err * √(2 * π * V) ≤ D / lam * (6 * √lam * L) :=
            mul_le_mul herr1 hsqrt (sqrt_nonneg _) (by positivity)
        _ = 6 * D * L / √lam := by
            nth_rewrite 1 [← mul_self_sqrt hlampos.le]
            field_simp
        _ ≤ L / 100 := by
            rw [div_le_iff₀ hslam]
            nlinarith
    have e2 : 0 < √(2 * π * V) := sqrt_pos.mpr (by have := pi_pos; positivity)
    rw [peak, one_div, inv_mul_eq_div, le_div_iff₀ e2]
    exact e1
  have hfin : |n * (j * q + c * K) - ⌊y⌋ - Z| ≤ 1 / 2 + L / 100 := by
    have e1 : |2 * peak V * (n * (j * q + c * K) - ⌊y⌋ - Z)| ≤
        2 * peak V * (1 / 2 + L / 100) := by
      rw [abs_le] at r1 r2 r3 ⊢
      constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * peak V)] at e1
    exact le_of_mul_le_mul_left e1 (by positivity)
  rw [hdelta] at hfin
  rw [abs_le] at hfin ⊢
  constructor <;> linarith [hfin.1, hfin.2]

theorem exists_not_dvd_near {j : ℕ} (hj : 2 ≤ j) (y : ℝ) :
    ∃ k : ℤ, ¬ (j : ℤ) ∣ k ∧ |(k : ℝ) - y| ≤ 1 := by
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  by_cases h : (j : ℤ) ∣ ⌊y⌋
  · refine ⟨⌊y⌋ + 1, fun h3 => ?_, ?_⟩
    · have h4 : (j : ℤ) ∣ 1 := (dvd_add_right h).mp h3
      have := Int.le_of_dvd one_pos h4
      omega
    · push_cast
      rw [abs_le]; constructor <;> linarith
  · exact ⟨⌊y⌋, h, by rw [abs_le]; constructor <;> linarith⟩

end

/-- No median point exists once the rarest of three horses is expected to win often enough. -/
theorem no_median_large : ∃ Λ : ℝ, 0 < Λ ∧ ∀ (n : ℕ) (c q : ℝ) (x : Fin 3 → ℝ), Sorted c q →
    1 ≤ n → Λ ≤ n * c → ¬ IsMedianPoint n (tri c q) x := by
  obtain ⟨j, hj500, hj⟩ := Nat.exists_infinite_primes 500
  obtain ⟨Λ, hΛ, hdir⟩ := direction_bound hj
  refine ⟨Λ, by linarith, fun n c q x h hn hlam hx => ?_⟩
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  obtain ⟨u1, u2, u3⟩ := unitLen_facts h hj.pos
  have hjR : (500 : ℝ) ≤ j := by exact_mod_cast hj500
  have third := third_div_var h hj.pos
  have key := hdir n c q x
  set L := unitLen c q j with hL
  have hjL : (j : ℝ) ≤ 1415 / 1000 * L :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg L]) (by positivity)
  have hL1 : 353 ≤ L := by linarith
  set A := n * c - x 2 - (1 - 2 * c) / 6 with hA
  set E : ℝ → ℝ := fun K => j * (n * q - x 1 - q * x 2) + A * K + (1 + c) / 6 * rho L K -
    (1 - 2 * q) / 6 * (j * chi L K) with hE
  -- each multiple of `L` is close to an admissible `K`
  have near : ∀ s : ℝ, |s| ≤ 2 → |E (s * L)| ≤ 53 / 10 + L / 100 := by
    intro s hs
    obtain ⟨k, hk, hkn⟩ := exists_not_dvd_near hj.two_le (j * q + s * L)
    set K := (k : ℝ) - j * q with hK
    have hKs : |K - s * L| ≤ 1 := by
      rw [hK, show (k : ℝ) - j * q - s * L = k - (j * q + s * L) by ring]; exact hkn
    have hKb : |K| ≤ 21 / 10 * L := by
      have e1 : K = (K - s * L) + s * L := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul s, abs_of_pos u1]
      have : |s| * L ≤ 2 * L := by gcongr
      linarith
    obtain ⟨g1, g2⟩ := key k h hn hlam hx hk hKb
    have hAb : |A| ≤ 19 / 6 := by
      rw [hA]; rw [abs_le] at g1 ⊢
      constructor <;> linarith [g1.1, g1.2]
    have e2 : E K = j * (n * q - x 1 - q * x 2) + K * (n * c - x 2) -
        triThird c q j K / (6 * triVar c q j K) := by
      rw [third K, hE, hA]; ring
    rw [← e2] at g2
    have e3 : E (s * L) = E K - A * (K - s * L) - (1 + c) / 6 * (rho L K - rho L (s * L)) +
        (1 - 2 * q) / 6 * (j * (chi L K - chi L (s * L))) := by rw [hE]; ring
    have b1 : |A * (K - s * L)| ≤ 19 / 6 := by
      rw [abs_mul]
      calc _ ≤ 19 / 6 * 1 := mul_le_mul hAb hKs (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have b2 : |(1 + c) / 6 * (rho L K - rho L (s * L))| ≤ 2 / 9 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + c) / 6)]
      calc _ ≤ 2 / 9 * 1 := mul_le_mul (by linarith) ((rho_lipschitz u1 _ _).trans hKs)
            (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have b3 : |(1 - 2 * q) / 6 * (j * (chi L K - chi L (s * L)))| ≤ 1 / 4 := by
      have c1 := (chi_lipschitz u1 K (s * L)).trans hKs
      have c2 : (j : ℝ) * |chi L K - chi L (s * L)| ≤ 1415 / 1000 := by
        calc _ ≤ 1415 / 1000 * L * |chi L K - chi L (s * L)| := by gcongr
          _ = 1415 / 1000 * (L * |chi L K - chi L (s * L)|) := by ring
          _ ≤ 1415 / 1000 * 1 := by gcongr
          _ = _ := by ring
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (by linarith : 0 ≤ (1 - 2 * q) / 6)]
      calc _ ≤ 1 / 6 * (1415 / 1000) := mul_le_mul (by linarith) c2 (by positivity) (by norm_num)
        _ ≤ _ := by norm_num
    rw [e3]
    rw [abs_le] at g2 b1 b2 b3 ⊢
    constructor <;> linarith [g2.1, g2.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have n1 := near 1 (by norm_num)
  have n2 := near (-1) (by norm_num)
  have n3 := near 2 (by norm_num)
  have n4 := near (-2) (by rw [abs_neg]; norm_num)
  have comb : 2 * (E (1 * L) - E (-1 * L)) - (E (2 * L) - E (-2 * L)) = (1 + c) * L / 5 := by
    simp only [hE, rho, chi]
    have : L ≠ 0 := u1.ne'
    field_simp
    ring
  rw [abs_le] at n1 n2 n3 n4
  have : L ≤ (1 + c) * L := by nlinarith
  linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, n4.1, n4.2]

end HorizonLawUndefeatedHorseRaceBets
