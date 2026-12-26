/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp

/-!
# Elementary Gaussian bounds

The two Gaussian integrals and the polynomial bounds used in the comparison of characteristic
functions, and a bound for the difference of two powers.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open MeasureTheory Real

theorem norm_pow_sub_pow_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * r ^ (n - 1) * ‖a - b‖ := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    have h2 : ‖a ^ n * (a - b)‖ ≤ r ^ n * ‖a - b‖ := by
      rw [norm_mul, norm_pow]
      gcongr
    have h3 : ‖(a ^ n - b ^ n) * b‖ ≤ n * r ^ (n - 1) * ‖a - b‖ * r := by
      rw [norm_mul]
      gcongr
    have h4 : (n : ℝ) * r ^ (n - 1) * ‖a - b‖ * r = n * r ^ n * ‖a - b‖ := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [h1, Nat.add_sub_cancel]
    push_cast
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ r ^ n * ‖a - b‖ + n * r ^ n * ‖a - b‖ := by rw [← h4]; exact add_le_add h2 h3
      _ = _ := by ring

/-- A polynomial factor costs a constant and a part of the Gaussian exponent. -/
theorem one_add_pow_mul_exp_le (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → (1 + y) ^ N ≤ C * exp (a * y) := by
  refine ⟨N.factorial / a ^ N * exp a, by positivity, fun y hy => ?_⟩
  have h := pow_div_factorial_le_exp (a * (1 + y)) (by positivity) N
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [mul_add, mul_one, exp_add] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable fun t : ℝ => exp (-b * t ^ 2) :=
  integrable_exp_neg_mul_sq hb

theorem integrable_sq_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ => t ^ 2 * exp (-b * t ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

/-- The second Gaussian moment, by one integration by parts. -/
theorem integral_sq_gauss {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * exp (-b * t ^ 2) = √(π / b) / (2 * b) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-b * t ^ 2)) (-(2 * b) * (t * exp (-b * t ^ 2)))
      t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-b)
    convert h1.exp using 1
    ring
  have hi : Integrable fun t : ℝ => t * exp (-b * t ^ 2) := integrable_mul_exp_neg_mul_sq hb
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t : ℝ => t) (u' := fun _ => 1)
    (v := fun t => exp (-b * t ^ 2)) (v' := fun t => -(2 * b) * (t * exp (-b * t ^ 2)))
    (fun t _ => hasDerivAt_id t) (fun t _ => hd t)
    (by
      have := (integrable_sq_gauss hb).const_mul (-(2 * b))
      refine this.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.mul_apply]
      ring)
    ((integrable_gauss hb).congr (ae_of_all _ fun t => by simp)) hi
  have h2 : ∫ t : ℝ, t * (-(2 * b) * (t * exp (-b * t ^ 2))) =
      -(2 * b) * ∫ t : ℝ, t ^ 2 * exp (-b * t ^ 2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  rw [h2] at h
  simp only [one_mul, integral_gaussian] at h
  rw [eq_div_iff (by positivity)]
  linarith

theorem abs_sin_sub_self_le (x : ℝ) : |sin x - x| ≤ |x| ^ 3 := by
  rcases le_or_gt |x| 1 with h | h
  · have h1 := sin_bound h
    have h2 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) h (by norm_num)
    have h3 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    calc |sin x - x| = |(sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6| := by ring_nf
      _ ≤ |sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
      _ ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by rw [h3]; gcongr
      _ ≤ |x| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have h1 : |sin x| ≤ |x| := abs_sin_le_abs
    have h2 : |sin x - x| ≤ |sin x| + |x| := abs_sub _ _
    have h3 : 1 ≤ |x| ^ 2 := one_le_pow₀ h.le
    by_cases h4 : 2 ≤ |x| ^ 2
    · nlinarith [abs_nonneg x]
    · have h5 : |x| < 2 := by nlinarith
      have hs : 0 ≤ sin |x| := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x)
        (by linarith [two_le_pi])
      have hs2 : sin |x| ≤ |x| := sin_le (abs_nonneg x)
      have h6 : |sin x - x| = |sin |x| - (|x|)| := by
        rcases abs_cases x with ⟨h7, -⟩ | ⟨h7, -⟩
        · rw [h7]
        · rw [h7, sin_neg, ← abs_neg]; ring_nf
      rw [h6, abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg x]

theorem abs_cos_sub_one_le (x : ℝ) : |cos x - 1| ≤ x ^ 2 := by
  have h1 := one_sub_sq_div_two_le_cos (x := x)
  have h2 := cos_le_one x
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

end HorizonLawUndefeatedHorseRaceBets
