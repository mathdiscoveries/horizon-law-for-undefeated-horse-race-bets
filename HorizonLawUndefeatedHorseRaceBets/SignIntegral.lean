/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Gauss
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The mean sign of a shifted Gaussian variable

`gaussSign x` is an oscillatory integral. In terms of probability it is `π` times the difference
between the probabilities that a standard Gaussian variable is less than `x` and more than `x`. This
is only its meaning, and no proof here uses it. The file has its Lipschitz
bound, its third order expansion at zero and its scaling.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real MeasureTheory

/-- The integral over the real line of `exp (-t² / 2) sin (x t) / t`. -/
def gaussSign (x : ℝ) : ℝ := ∫ t : ℝ, exp (-(1 / 2) * t ^ 2) * (sin (x * t) / t)

theorem abs_sin_mul_div_le (x t : ℝ) : |sin (x * t) / t| ≤ |x| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr ht), ← abs_mul]
    exact abs_sin_le_abs

theorem integrable_gaussSign {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable fun t : ℝ => exp (-b * t ^ 2) * (sin (x * t) / t) := by
  refine ((integrable_gauss hb).mul_const |x|).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact (Measurable.mul (by fun_prop) ((by fun_prop : Measurable fun t : ℝ => sin (x * t)).div
      measurable_id)).aestronglyMeasurable
  · rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (abs_sin_mul_div_le x t) (exp_pos _).le

theorem integral_gauss_half : ∫ t : ℝ, exp (-(1 / 2) * t ^ 2) = √(2 * π) := by
  rw [integral_gaussian]; congr 1; ring

theorem abs_gaussSign_sub_le (x y : ℝ) : |gaussSign x - gaussSign y| ≤ √(2 * π) * |x - y| := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  rw [gaussSign, gaussSign, ← integral_sub (integrable_gaussSign hb x) (integrable_gaussSign hb y),
    ← integral_gauss_half, ← integral_mul_const |x - y| fun t : ℝ => exp (-(1 / 2) * t ^ 2)]
  change ‖(_ : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le ((integrable_gauss hb).mul_const _) (ae_of_all _ fun t => ?_)
  rw [← mul_sub, norm_mul, norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [← sub_div, norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr ht), ← abs_mul, sub_mul]
    exact abs_sin_sub_sin_le _ _

theorem abs_sin_sub_cubic_le (x : ℝ) : |sin x - (x - x ^ 3 / 6)| ≤ 3 * |x| ^ 5 := by
  rcases le_or_gt |x| 1 with h | h
  · have h1 := sin_bound h
    have h2 : 0 ≤ |x| ^ 5 := by positivity
    linarith
  · have h1 := abs_sin_le_one x
    have h2 : (1 : ℝ) ≤ |x| ^ 5 := one_le_pow₀ h.le
    have h3 : |x| ≤ |x| ^ 5 := le_self_pow₀ h.le (by norm_num)
    have h4 : |x| ^ 3 ≤ |x| ^ 5 := pow_le_pow_right₀ h.le (by norm_num)
    have h5 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    have h6 := abs_sub (sin x) (x - x ^ 3 / 6)
    have h7 := abs_sub x (x ^ 3 / 6)
    linarith

/-- The third order expansion at zero, with a bound that holds for every real number. -/
theorem gaussSign_cubic : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
    |gaussSign x - √(2 * π) * (x - x ^ 3 / 6)| ≤ C * |x| ^ 5 := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have i4 : Integrable fun t : ℝ => t ^ 4 * exp (-(1 / 2) * t ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 4) (by norm_num)
  have hnn : 0 ≤ ∫ t : ℝ, t ^ 4 * exp (-(1 / 2) * t ^ 2) := integral_nonneg fun t => by positivity
  refine ⟨3 * (∫ t : ℝ, t ^ 4 * exp (-(1 / 2) * t ^ 2)) + 1, by positivity, fun x => ?_⟩
  have i0 := integrable_gauss hb
  have i2 := integrable_sq_gauss hb
  have e2 : ∫ t : ℝ, t ^ 2 * exp (-(1 / 2) * t ^ 2) = √(2 * π) := by
    rw [integral_sq_gauss hb]
    rw [show π / (1 / 2) = 2 * π by ring]; ring
  have e : √(2 * π) * (x - x ^ 3 / 6) = ∫ t : ℝ, (x * exp (-(1 / 2) * t ^ 2) -
      x ^ 3 / 6 * (t ^ 2 * exp (-(1 / 2) * t ^ 2))) := by
    rw [integral_sub (i0.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e2,
      integral_gauss_half]
    ring
  have i5 : Integrable fun t : ℝ => x * exp (-(1 / 2) * t ^ 2) -
      x ^ 3 / 6 * (t ^ 2 * exp (-(1 / 2) * t ^ 2)) := (i0.const_mul _).sub (i2.const_mul _)
  rw [e, gaussSign, ← integral_sub (integrable_gaussSign hb x) i5]
  have hb2 : ‖∫ t : ℝ, (exp (-(1 / 2) * t ^ 2) * (sin (x * t) / t) - (x * exp (-(1 / 2) * t ^ 2) -
      x ^ 3 / 6 * (t ^ 2 * exp (-(1 / 2) * t ^ 2))))‖ ≤
      ∫ t : ℝ, 3 * |x| ^ 5 * (t ^ 4 * exp (-(1 / 2) * t ^ 2)) := by
    refine norm_integral_le_of_norm_le (i4.const_mul _) ?_
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht
    have h1 : exp (-(1 / 2) * t ^ 2) * (sin (x * t) / t) - (x * exp (-(1 / 2) * t ^ 2) -
        x ^ 3 / 6 * (t ^ 2 * exp (-(1 / 2) * t ^ 2))) =
        exp (-(1 / 2) * t ^ 2) * ((sin (x * t) - (x * t - (x * t) ^ 3 / 6)) / t) := by
      field_simp
    rw [h1, norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs, abs_div]
    have h2 : |sin (x * t) - (x * t - (x * t) ^ 3 / 6)| / |t| ≤ 3 * |x| ^ 5 * t ^ 4 := by
      rw [div_le_iff₀ (abs_pos.mpr ht)]
      refine (abs_sin_sub_cubic_le _).trans (le_of_eq ?_)
      rw [abs_mul, mul_pow, ← (show Even 4 by decide).pow_abs t]; ring
    calc _ ≤ exp (-(1 / 2) * t ^ 2) * (3 * |x| ^ 5 * t ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = _ := by ring
  rw [integral_const_mul, norm_eq_abs] at hb2
  have : 0 ≤ |x| ^ 5 := by positivity
  linarith

theorem integral_sin_gauss {W : ℝ} (hW : 0 < W) (a : ℝ) :
    ∫ t : ℝ, exp (-(W / 2) * t ^ 2) * (sin (a * t) / t) = gaussSign (a / √W) := by
  have hs : 0 < √W := sqrt_pos.mpr hW
  have h := Measure.integral_comp_mul_left
    (fun t : ℝ => exp (-(1 / 2) * t ^ 2) * (sin (a / √W * t) / t)) √W
  have e : (fun t : ℝ => exp (-(1 / 2) * (√W * t) ^ 2) * (sin (a / √W * (√W * t)) / (√W * t))) =
      fun t : ℝ => (√W)⁻¹ * (exp (-(W / 2) * t ^ 2) * (sin (a * t) / t)) := by
    funext t
    rw [mul_pow, sq_sqrt hW.le, show a / √W * (√W * t) = a * t by field_simp,
      show -(1 / 2) * (W * t ^ 2) = -(W / 2) * t ^ 2 by ring, div_mul_eq_div_div_swap]
    ring
  rw [e, integral_const_mul, abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_pos.mpr hs).ne' h

end HorizonLawUndefeatedHorseRaceBets
