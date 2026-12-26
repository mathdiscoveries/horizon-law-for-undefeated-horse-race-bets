/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Records
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# An inversion formula for the sign of an integer sum

For an integer-valued sum `L` over the races and an integer `k`, the probabilities `P(L = k)` and
`P(L > k) - P(L < k)` are integrals over `(-π, π]` that involve the characteristic function. The
second one has the kernel `cot (t / 2)`, because `∫ sin (j t) cot (t / 2) dt` over that interval is
`2 π` times the sign of the integer `j`. No tail sum and no comparison of a sum with an integral is
needed.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open MeasureTheory Real

variable {m n : ℕ}

/-- The kernel `cot (t / 2)`, with the value `0` at `t = 0`. -/
def cotHalf (t : ℝ) : ℝ := cos (t / 2) / sin (t / 2)

/-- The characteristic function of the value of `l` at the winner of one race. -/
def charSum (p : Fin m → ℝ) (l : Fin m → ℤ) (t : ℝ) : ℂ :=
  ∑ i, (p i : ℂ) * Complex.exp (((l i : ℝ) * t : ℝ) * Complex.I)

/-- The characteristic function of `runSumInt l - k` over `n` races. -/
def osc (n : ℕ) (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) (t : ℝ) : ℂ :=
  charSum p l t ^ n * Complex.exp (((-(k : ℝ)) * t : ℝ) * Complex.I)

theorem osc_eq_sum (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) (t : ℝ) :
    osc n p l k t = ∑ w : Fin n → Fin m,
      (recordProb p w : ℂ) * Complex.exp ((((runSumInt l w - k : ℤ) : ℝ) * t : ℝ) * Complex.I) := by
  rw [osc, charSum, ← sum_prod_records, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add, recordProb]
  push_cast
  congr 2
  rw [← Finset.sum_mul, runSumInt]
  push_cast
  rw [← Finset.sum_mul]
  ring

theorem osc_re (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) (t : ℝ) :
    (osc n p l k t).re = ∑ w : Fin n → Fin m,
      recordProb p w * cos (((runSumInt l w - k : ℤ) : ℝ) * t) := by
  rw [osc_eq_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem osc_im (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) (t : ℝ) :
    (osc n p l k t).im = ∑ w : Fin n → Fin m,
      recordProb p w * sin (((runSumInt l w - k : ℤ) : ℝ) * t) := by
  rw [osc_eq_sum, Complex.im_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem integral_cos_int (j : ℤ) :
    ∫ t in (-π)..π, cos ((j : ℝ) * t) = if j = 0 then 2 * π else 0 := by
  split_ifs with h
  · subst h
    simp
    ring
  · have hj : (j : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hj, integral_cos]
    simp [Real.sin_int_mul_pi]

theorem sin_half_ne_zero {t : ℝ} (h0 : t ≠ 0) (h : |t| ≤ π) : sin (t / 2) ≠ 0 := by
  have h2 := abs_le.mp h
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])).ne
  · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'

theorem sin_nat_mul_cotHalf {t : ℝ} (h : sin (t / 2) ≠ 0) (j : ℕ) :
    sin ((j : ℝ) * t) * cotHalf t =
      ∑ i ∈ Finset.range j, (cos (((i + 1 : ℕ) : ℤ) * t) + cos (((i : ℕ) : ℤ) * t)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, cotHalf]
    obtain ⟨a, ha⟩ : ∃ a, a = (j : ℝ) * t + t / 2 := ⟨_, rfl⟩
    push_cast
    rw [show ((j : ℝ) + 1) * t = a + t / 2 by rw [ha]; ring,
      show (j : ℝ) * t = a - t / 2 by rw [ha]; ring, sin_add, sin_sub, cos_add, cos_sub]
    field_simp
    ring

theorem ae_ne_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  simp [ae_iff, measure_singleton]

theorem sin_nat_cotHalf (j : ℕ) :
    IntervalIntegrable (fun t => sin ((j : ℝ) * t) * cotHalf t) volume (-π) π ∧
    ∫ t in (-π)..π, sin ((j : ℝ) * t) * cotHalf t = if j = 0 then 0 else 2 * π := by
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc (-π) π →
      ∑ i ∈ Finset.range j, (cos (((i + 1 : ℕ) : ℤ) * t) + cos (((i : ℕ) : ℤ) * t)) =
        sin ((j : ℝ) * t) * cotHalf t := by
    filter_upwards [ae_ne_zero] with t ht hmem
    rw [Set.uIoc_of_le (by linarith [pi_pos])] at hmem
    exact (sin_nat_mul_cotHalf (sin_half_ne_zero ht (abs_le.mpr ⟨hmem.1.le, hmem.2⟩)) j).symm
  have hint : IntervalIntegrable (fun t => ∑ i ∈ Finset.range j,
      (cos (((i + 1 : ℕ) : ℤ) * t) + cos (((i : ℕ) : ℤ) * t))) volume (-π) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum
    (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : ∀ i : ℕ, ∫ t in (-π)..π, (cos (((i + 1 : ℕ) : ℤ) * t) + cos (((i : ℕ) : ℤ) * t)) =
      if i = 0 then 2 * π else 0 := by
    intro i
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int, integral_cos_int]
    have : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [ite_eq_right this, zero_add]
    simp
  simp only [h1]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [Finset.sum_ite_eq' (Finset.range j) 0 (fun _ => 2 * π)]
    simp [hj, hj.ne']

/-- The sign integral. -/
theorem sin_int_cotHalf (j : ℤ) :
    IntervalIntegrable (fun t => sin ((j : ℝ) * t) * cotHalf t) volume (-π) π ∧
    ∫ t in (-π)..π, sin ((j : ℝ) * t) * cotHalf t = 2 * π * (j.sign : ℝ) := by
  obtain ⟨a, rfl | rfl⟩ := j.eq_nat_or_neg
  · have h := sin_nat_cotHalf a
    refine ⟨by exact_mod_cast h.1, ?_⟩
    rw [Int.cast_natCast, h.2]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [Int.sign_natCast_of_ne_zero ha.ne']
      simp [ha.ne']
  · have h := sin_nat_cotHalf a
    have heq : (fun t => sin (((-(a : ℤ) : ℤ) : ℝ) * t) * cotHalf t) =
        fun t => -(sin ((a : ℝ) * t) * cotHalf t) := by
      ext t
      push_cast
      rw [neg_mul, sin_neg, neg_mul]
    rw [heq]
    refine ⟨h.1.neg, ?_⟩
    rw [intervalIntegral.integral_neg, h.2, Int.sign_neg]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [Int.sign_natCast_of_ne_zero ha.ne']
      simp [ha.ne']

/-- The integrand of the sign formula, as a function on the whole line. -/
def signKernel (n : ℕ) (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) : ℝ → ℝ :=
  (Set.Ioc (-π) π).indicator fun t => (osc n p l k t).im * cotHalf t

/-- The integrand of the formula for one value, as a function on the whole line. -/
def atomKernel (n : ℕ) (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) : ℝ → ℝ :=
  (Set.Ioc (-π) π).indicator fun t => (osc n p l k t).re

/-- The formula for `P(L > k) - P(L < k)`. -/
theorem sign_formula (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) :
    Integrable (signKernel n p l k) ∧
    ∫ t, signKernel n p l k t = 2 * π *
      (mass n p {w | k < runSumInt l w} - mass n p {w | runSumInt l w < k}) := by
  classical
  have hle : -π ≤ π := by linarith [pi_pos]
  have hfun : (fun t => (osc n p l k t).im * cotHalf t) = fun t => ∑ w : Fin n → Fin m,
      recordProb p w * (sin (((runSumInt l w - k : ℤ) : ℝ) * t) * cotHalf t) := by
    ext t
    rw [osc_im, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hint : ∀ w : Fin n → Fin m, IntervalIntegrable (fun t => recordProb p w *
      (sin (((runSumInt l w - k : ℤ) : ℝ) * t) * cotHalf t)) volume (-π) π := fun w =>
    (sin_int_cotHalf _).1.const_mul _
  constructor
  · rw [signKernel, integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hle, hfun]
    convert IntervalIntegrable.sum Finset.univ fun w _ => hint w using 1
    ext t
    simp
  · rw [signKernel, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hle, hfun,
      intervalIntegral.integral_finsetSum fun w _ => hint w]
    simp only [intervalIntegral.integral_const_mul, (sin_int_cotHalf _).2, mass,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rcases lt_trichotomy (runSumInt l w) k with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg (by omega), ite_eq_right (by omega), ite_eq_left h]
      push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), h]; simp
    · rw [Int.sign_eq_one_of_pos (by omega), ite_eq_left h, ite_eq_right (by omega)]
      push_cast; ring

/-- The formula for `P(L = k)`. -/
theorem atom_formula (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ) :
    Integrable (atomKernel n p l k) ∧
    ∫ t, atomKernel n p l k t = 2 * π * mass n p {w | runSumInt l w = k} := by
  classical
  have hle : -π ≤ π := by linarith [pi_pos]
  have hfun : (fun t => (osc n p l k t).re) = fun t => ∑ w : Fin n → Fin m,
      recordProb p w * cos (((runSumInt l w - k : ℤ) : ℝ) * t) := by
    ext t
    rw [osc_re]
  have hint : ∀ w : Fin n → Fin m, IntervalIntegrable (fun t => recordProb p w *
      cos (((runSumInt l w - k : ℤ) : ℝ) * t)) volume (-π) π := fun w =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · rw [atomKernel, integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hle, hfun]
    convert IntervalIntegrable.sum Finset.univ fun w _ => hint w using 1
    ext t
    simp
  · rw [atomKernel, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hle, hfun,
      intervalIntegral.integral_finsetSum fun w _ => hint w]
    simp only [intervalIntegral.integral_const_mul, integral_cos_int, mass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, sub_eq_zero]
    split_ifs <;> ring

/-! ## Bounds for the kernel -/

theorem cotHalf_neg (t : ℝ) : cotHalf (-t) = -cotHalf t := by
  rw [cotHalf, cotHalf, neg_div, cos_neg, sin_neg, div_neg]

theorem cotHalf_bounds_pos {t : ℝ} (h0 : 0 < t) (h : t ≤ π) :
    2 / t - t / 4 ≤ cotHalf t ∧ cotHalf t ≤ 2 / t ∧ 0 ≤ cotHalf t := by
  have hs : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 ≤ cos (t / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  refine ⟨?_, ?_, div_nonneg hc hs.le⟩
  · have h1 : 1 - (t / 2) ^ 2 / 2 ≤ cos (t / 2) := one_sub_sq_div_two_le_cos
    have h2 : sin (t / 2) ≤ t / 2 := sin_le (by linarith)
    calc 2 / t - t / 4 = (1 - (t / 2) ^ 2 / 2) / (t / 2) := by field_simp; ring
      _ ≤ cos (t / 2) / (t / 2) := by gcongr
      _ ≤ cos (t / 2) / sin (t / 2) := by gcongr
  · rw [cotHalf, div_le_div_iff₀ hs h0]
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [cos_pi_div_two]
      simp
    · have hc' : 0 < cos (t / 2) :=
        cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
      have h3 := lt_tan (x := t / 2) (by linarith) (by linarith)
      rw [tan_eq_sin_div_cos, lt_div_iff₀ hc'] at h3
      linarith

theorem abs_cotHalf_le {t : ℝ} (h0 : t ≠ 0) (h : |t| ≤ π) : |cotHalf t| ≤ 2 / |t| := by
  have key : ∀ s : ℝ, 0 < s → s ≤ π → |cotHalf s| ≤ 2 / s := fun s hs hs' => by
    obtain ⟨-, h2, h3⟩ := cotHalf_bounds_pos hs hs'
    rwa [abs_of_nonneg h3]
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [abs_of_neg h1] at h ⊢
    have := key (-t) (by linarith) h
    rwa [cotHalf_neg, abs_neg] at this
  · rw [abs_of_pos h1] at h ⊢
    exact key t h1 h

theorem abs_cotHalf_sub_le {t : ℝ} (h0 : t ≠ 0) (h : |t| ≤ π) :
    |cotHalf t - 2 / t| ≤ |t| / 4 := by
  have key : ∀ s : ℝ, 0 < s → s ≤ π → |cotHalf s - 2 / s| ≤ s / 4 := fun s hs hs' => by
    obtain ⟨h1, h2, h3⟩ := cotHalf_bounds_pos hs hs'
    rw [abs_le]
    constructor <;> linarith
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [abs_of_neg h1] at h ⊢
    have := key (-t) (by linarith) h
    rw [cotHalf_neg, div_neg, ← neg_sub', abs_neg] at this
    simpa using this
  · rw [abs_of_pos h1] at h ⊢
    exact key t h1 h

end HorizonLawUndefeatedHorseRaceBets
