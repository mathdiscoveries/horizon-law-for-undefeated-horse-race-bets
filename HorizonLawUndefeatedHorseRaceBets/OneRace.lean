/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Lattice
public import HorizonLawUndefeatedHorseRaceBets.Gauss
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The characteristic function near zero

For an integer value `l` of the winner of one race, with mean `mu`, variance `v` and third central
moment `c`, the characteristic function of the sum over `n ≥ 1` races minus an integer `k` is
compared with `exp (-(n v) t ^ 2 / 2 + i (d t - n c t ^ 3 / 6))` for `B |t| ≤ 1`, where `B` bounds
`|l - mu|` and `d = n mu - k`.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open MeasureTheory Real

variable {m n : ℕ}

/-- The Gaussian with a cubic phase that approximates `osc` near zero. -/
def approx (V d K t : ℝ) : ℂ :=
  Complex.exp (((-(V * t ^ 2 / 2) : ℝ) : ℂ) + ((d * t - K * t ^ 3 / 6 : ℝ) : ℂ) * Complex.I)

/-- The data of one race: `p` is a probability vector, and the integer value `l` of the winner has
mean `mu`, variance `v`, third central moment `c`, and distance at most `B` from its mean. -/
structure StepLaw (p : Fin m → ℝ) (l : Fin m → ℤ) (mu v c B : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq : ∑ i, p i = 1
  mean_eq : ∑ i, p i * l i = mu
  var_eq : ∑ i, p i * (l i - mu) ^ 2 = v
  third_eq : ∑ i, p i * (l i - mu) ^ 3 = c
  bound : ∀ i, |(l i : ℝ) - mu| ≤ B

namespace StepLaw

variable {p : Fin m → ℝ} {l : Fin m → ℤ} {mu v c B : ℝ}

theorem bound_nonneg (h : StepLaw p l mu v c B) : 0 ≤ B := by
  have : Nonempty (Fin m) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := h.sum_eq
    simp at this
  obtain ⟨i⟩ := this
  exact (abs_nonneg _).trans (h.bound i)

theorem var_nonneg (h : StepLaw p l mu v c B) : 0 ≤ v := by
  rw [← h.var_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)

theorem var_le (h : StepLaw p l mu v c B) : v ≤ B ^ 2 := by
  rw [← h.var_eq, ← one_mul (B ^ 2), ← h.sum_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2

theorem abs_third_le (h : StepLaw p l mu v c B) : |c| ≤ B * v := by
  rw [← h.var_eq, ← h.third_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (h.nonneg i), abs_pow, pow_succ, sq_abs]
  have h1 := mul_le_mul_of_nonneg_left (h.bound i)
    (mul_nonneg (h.nonneg i) (sq_nonneg ((l i : ℝ) - mu)))
  linarith

/-- The centred characteristic function of one race. -/
theorem centred_eq (h : StepLaw p l mu v c B) (t : ℝ) :
    charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I) =
      ∑ i, (p i : ℂ) * Complex.exp ((((l i : ℝ) - mu) * t : ℝ) * Complex.I) := by
  have := h.nonneg
  rw [charSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

theorem exp_taylor {y : ℝ} (hy : |y| ≤ 1) :
    ‖Complex.exp ((y : ℂ) * Complex.I) -
      (1 + y * Complex.I - y ^ 2 / 2 - y ^ 3 / 6 * Complex.I)‖ ≤ 5 / 96 * y ^ 4 := by
  have hn : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
  have h := Complex.exp_bound (x := (y : ℂ) * Complex.I) (by rwa [hn]) (n := 4) (by norm_num)
  rw [hn, pow_abs, abs_of_nonneg (by positivity)] at h
  have h2 : ∑ j ∈ Finset.range 4, ((y : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) =
      1 + y * Complex.I - y ^ 2 / 2 - y ^ 3 / 6 * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    have h3 : (Complex.I) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    simp only [mul_pow, Complex.I_sq, h3]
    push_cast
    ring
  rw [h2] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

/-- Third-order expansion of the centred characteristic function. -/
theorem centred_taylor (h : StepLaw p l mu v c B) {t : ℝ} (ht : B * |t| ≤ 1) :
    ‖charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I) -
      (1 - v * t ^ 2 / 2 - c * t ^ 3 / 6 * Complex.I)‖ ≤ 5 / 96 * (B ^ 2 * v * t ^ 4) := by
  have hy : ∀ i, |((l i : ℝ) - mu) * t| ≤ 1 := fun i => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (h.bound i) (abs_nonneg t)).trans ht
  have hsum : (1 - (v : ℂ) * t ^ 2 / 2 - c * t ^ 3 / 6 * Complex.I) =
      ∑ i, (p i : ℂ) * (1 + (((l i : ℝ) - mu) * t : ℝ) * Complex.I -
        (((l i : ℝ) - mu) * t : ℝ) ^ 2 / 2 - (((l i : ℝ) - mu) * t : ℝ) ^ 3 / 6 * Complex.I) := by
    have e0 : (∑ i, (p i : ℂ)) = 1 := by exact_mod_cast h.sum_eq
    have e1 : (∑ i, (p i : ℂ) * ((l i : ℂ) - mu)) = 0 := by
      have : (∑ i, p i * ((l i : ℝ) - mu)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, h.mean_eq, ← Finset.sum_mul, h.sum_eq]
        ring
      exact_mod_cast this
    have e2 : (∑ i, (p i : ℂ) * ((l i : ℂ) - mu) ^ 2) = v := by exact_mod_cast h.var_eq
    have e3 : (∑ i, (p i : ℂ) * ((l i : ℂ) - mu) ^ 3) = c := by exact_mod_cast h.third_eq
    have : ∀ i, (p i : ℂ) * (1 + (((l i : ℝ) - mu) * t : ℝ) * Complex.I -
        (((l i : ℝ) - mu) * t : ℝ) ^ 2 / 2 - (((l i : ℝ) - mu) * t : ℝ) ^ 3 / 6 * Complex.I) =
        (p i : ℂ) + (p i : ℂ) * ((l i : ℂ) - mu) * (t * Complex.I) -
          (p i : ℂ) * ((l i : ℂ) - mu) ^ 2 * (t ^ 2 / 2) -
          (p i : ℂ) * ((l i : ℂ) - mu) ^ 3 * (t ^ 3 / 6 * Complex.I) := fun i => by
      push_cast; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, e0, e1, e2,
      e3]
    ring
  rw [h.centred_eq, hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← h.var_eq]
  have hr : 5 / 96 * (B ^ 2 * (∑ i, p i * ((l i : ℝ) - mu) ^ 2) * t ^ 4) =
      ∑ i, p i * (5 / 96 * (B ^ 2 * ((l i : ℝ) - mu) ^ 2 * t ^ 4)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hr]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.nonneg i)]
  refine mul_le_mul_of_nonneg_left ((exp_taylor (hy i)).trans ?_) (h.nonneg i)
  have h1 : ((l i : ℝ) - mu) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
  have h2 : (((l i : ℝ) - mu) * t) ^ 4 =
      ((l i : ℝ) - mu) ^ 2 * (((l i : ℝ) - mu) ^ 2 * t ^ 4) := by ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ ((l i : ℝ) - mu) ^ 2 * t ^ 4)
  linarith

theorem small_facts (h : StepLaw p l mu v c B) {t : ℝ} (ht : B * |t| ≤ 1) :
    0 ≤ v * t ^ 2 ∧ v * t ^ 2 ≤ 1 ∧ B ^ 2 * v * t ^ 4 ≤ v * t ^ 2 ∧
      |c * t ^ 3| ≤ v * t ^ 2 := by
  have hB := h.bound_nonneg
  have hv := h.var_nonneg
  have hB2 : B ^ 2 * t ^ 2 ≤ 1 := by
    have : (B * |t|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ht
    rwa [mul_pow, sq_abs] at this
  have hu : 0 ≤ v * t ^ 2 := by positivity
  refine ⟨hu, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right h.var_le (sq_nonneg t)).trans hB2
  · have := mul_le_mul_of_nonneg_left hB2 hu
    calc _ = v * t ^ 2 * (B ^ 2 * t ^ 2) := by ring
      _ ≤ _ := by linarith
  · rw [abs_mul, abs_pow]
    calc |c| * |t| ^ 3 ≤ B * v * |t| ^ 3 := by gcongr; exact h.abs_third_le
      _ = v * |t| ^ 2 * (B * |t|) := by ring
      _ ≤ v * |t| ^ 2 * 1 := by gcongr
      _ = _ := by rw [sq_abs, mul_one]

/-- The Gaussian bound for one race near zero. -/
theorem norm_centred_le (h : StepLaw p l mu v c B) {t : ℝ} (ht : B * |t| ≤ 1) :
    ‖charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I)‖ ≤ exp (-(v * t ^ 2 / 4)) := by
  obtain ⟨h0, h1, h2, h3⟩ := h.small_facts ht
  have h4 : ‖(1 - (v : ℂ) * t ^ 2 / 2 - c * t ^ 3 / 6 * Complex.I)‖ ≤
      (1 - v * t ^ 2 / 2) + |c * t ^ 3| / 6 := by
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · have : (1 - (v : ℂ) * t ^ 2 / 2) = ((1 - v * t ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · have : (c : ℂ) * t ^ 3 / 6 * Complex.I = ((c * t ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
      norm_num
  have h5 := h.centred_taylor ht
  have h6 := norm_le_insert' (charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I))
    (1 - (v : ℂ) * t ^ 2 / 2 - c * t ^ 3 / 6 * Complex.I)
  have h7 := add_one_le_exp (-(v * t ^ 2 / 4))
  linarith

/-- One race: comparison with the exponential of the cubic polynomial. -/
theorem norm_centred_sub_exp_le (h : StepLaw p l mu v c B) {t : ℝ} (ht : B * |t| ≤ 1) :
    ‖charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I) -
      Complex.exp (((-(v * t ^ 2 / 2) : ℝ) : ℂ) + ((-(c * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I)‖ ≤
      B ^ 2 * v * t ^ 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := h.small_facts ht
  set z : ℂ := ((-(v * t ^ 2 / 2) : ℝ) : ℂ) + ((-(c * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I with hz
  have hzn : ‖z‖ ≤ 2 / 3 * (v * t ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_neg, abs_of_nonneg (by linarith : 0 ≤ v * t ^ 2 / 2), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hz1 := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have hz2 : ‖z‖ ^ 2 ≤ 4 / 9 * (B ^ 2 * v * t ^ 4) := by
    have h4 : ‖z‖ ^ 2 ≤ (2 / 3 * (v * t ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzn 2
    have h5 := mul_le_mul_of_nonneg_right h.var_le
      (by have := h.var_nonneg; positivity : 0 ≤ v * t ^ 4)
    calc _ ≤ _ := h4
      _ = 4 / 9 * (v * (v * t ^ 4)) := by ring
      _ ≤ 4 / 9 * (B ^ 2 * (v * t ^ 4)) := by gcongr
      _ = _ := by ring
  have h5 := h.centred_taylor ht
  have h6 : (1 - (v : ℂ) * t ^ 2 / 2 - c * t ^ 3 / 6 * Complex.I) = 1 + z := by
    rw [hz]; push_cast; ring
  rw [h6] at h5
  have h7 : 0 ≤ B ^ 2 * v * t ^ 4 := by have := h.var_nonneg; positivity
  calc _ = ‖(charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I) - (1 + z)) -
        (Complex.exp z - 1 - z)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 5 / 96 * (B ^ 2 * v * t ^ 4) + 4 / 9 * (B ^ 2 * v * t ^ 4) :=
        add_le_add h5 (hz1.trans hz2)
    _ ≤ _ := by linarith

/-- `n` races: the comparison near zero. -/
theorem norm_osc_sub_approx_le (h : StepLaw p l mu v c B) (hn : 1 ≤ n) (k : ℤ) {t : ℝ}
    (ht : B * |t| ≤ 1) :
    ‖osc n p l k t - approx (n * v) (n * mu - k) (n * c) t‖ ≤
      2 * (B ^ 2 * (n * v) * t ^ 4) * exp (-(n * v * t ^ 2 / 4)) := by
  obtain ⟨h0, h1, h2, h3⟩ := h.small_facts ht
  set a := charSum p l t * Complex.exp (((-mu) * t : ℝ) * Complex.I) with ha
  set b := Complex.exp (((-(v * t ^ 2 / 2) : ℝ) : ℂ) + ((-(c * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I)
    with hb
  set e := Complex.exp ((((n : ℝ) * mu - k) * t : ℝ) * Complex.I) with he
  have h4 : osc n p l k t = a ^ n * e := by
    rw [ha, he, osc, mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have h5 : approx (n * v) (n * mu - k) (n * c) t = b ^ n * e := by
    rw [hb, he, approx, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have he1 : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  have hb1 : ‖b‖ ≤ exp (-(v * t ^ 2 / 4)) := by
    rw [hb, Complex.norm_exp]
    refine exp_le_exp.mpr ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im]
    linarith
  rw [h4, h5, ← sub_mul, norm_mul, he1, mul_one]
  refine (norm_pow_sub_pow_le (h.norm_centred_le ht) hb1 n).trans ?_
  have h6 := h.norm_centred_sub_exp_le ht
  have h7 : exp (-(v * t ^ 2 / 4)) ^ (n - 1) ≤ 2 * exp (-(n * v * t ^ 2 / 4)) := by
    rw [← exp_nat_mul, Nat.cast_sub hn]
    have h8 : ((n : ℝ) - (1 : ℕ)) * -(v * t ^ 2 / 4) = v * t ^ 2 / 4 + -(n * v * t ^ 2 / 4) := by
      push_cast; ring
    rw [h8, exp_add]
    have h9 : exp (v * t ^ 2 / 4) ≤ 2 := by
      have h10 : exp (v * t ^ 2 / 4) ≤ exp (1 / 4) := exp_le_exp.mpr (by linarith)
      have h11 := exp_one_lt_d9
      have h12 : exp (1 / 4) ^ 4 = exp 1 := by rw [← exp_nat_mul]; norm_num
      have h13 : exp (1 / 4) ≤ 2 := by
        by_contra hcon
        have : (2 : ℝ) ^ 4 < exp (1 / 4) ^ 4 :=
          pow_lt_pow_left₀ (not_le.mp hcon) (by norm_num) (by norm_num)
        rw [h12] at this
        linarith
      linarith
    gcongr
  calc (n : ℝ) * exp (-(v * t ^ 2 / 4)) ^ (n - 1) * ‖a - b‖ ≤
        n * (2 * exp (-(n * v * t ^ 2 / 4))) * (B ^ 2 * v * t ^ 4) := by gcongr
    _ = _ := by ring

end StepLaw

end HorizonLawUndefeatedHorseRaceBets
