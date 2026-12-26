/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Means of functions of a number of successes

`successMean c n F` is the mean of `F N` when `N` is the number of successes in `n` independent
trials of success probability `c`, defined by conditioning on the first trial. The file has the
moments and the exponential identity that the range of small expected counts needs.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real MeasureTheory

/-- The mean of `F N` for the number `N` of successes in `n` independent trials. -/
def successMean (c : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, F => F 0
  | n + 1, F => (1 - c) * successMean c n F + c * successMean c n fun s => F (s + 1)

variable {c : ℝ}

theorem successMean_add (n : ℕ) (F G : ℕ → ℝ) :
    successMean c n (fun s => F s + G s) = successMean c n F + successMean c n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [successMean, ih]; ring

theorem successMean_mul (n : ℕ) (a : ℝ) (F : ℕ → ℝ) :
    successMean c n (fun s => a * F s) = a * successMean c n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [successMean, ih]; ring

theorem successMean_const (n : ℕ) (a : ℝ) : successMean c n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [successMean, ih]; ring

theorem successMean_mono (h0 : 0 ≤ c) (h1 : c ≤ 1) (n : ℕ) {F G : ℕ → ℝ} (h : ∀ s, F s ≤ G s) :
    successMean c n F ≤ successMean c n G := by
  induction n generalizing F G with
  | zero => exact h 0
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (by linarith))
      (mul_le_mul_of_nonneg_left (ih fun s => h (s + 1)) h0)

theorem abs_successMean_le (h0 : 0 ≤ c) (h1 : c ≤ 1) (n : ℕ) (F : ℕ → ℝ) :
    |successMean c n F| ≤ successMean c n fun s => |F s| := by
  rw [abs_le]
  constructor
  · have := successMean_mono h0 h1 n (fun s => neg_abs_le (F s))
    have e : successMean c n (fun s => -|F s|) = -successMean c n fun s => |F s| := by
      have := successMean_mul (c := c) n (-1) fun s => |F s|
      simpa using this
    linarith
  · exact successMean_mono h0 h1 n fun s => le_abs_self (F s)

theorem successMean_sub_const (n : ℕ) (a : ℝ) :
    successMean c n (fun s => (s : ℝ) - a) = n * c - a := by
  induction n generalizing a with
  | zero => simp [successMean]
  | succ n ih =>
    have e : (fun s : ℕ => ((s + 1 : ℕ) : ℝ) - a) = fun s : ℕ => (s : ℝ) - (a - 1) := by
      funext s; push_cast; ring
    simp only [successMean]
    rw [e, ih, ih]; push_cast; ring

theorem successMean_sq (n : ℕ) (a : ℝ) :
    successMean c n (fun s => ((s : ℝ) - a) ^ 2) = n * c * (1 - c) + (n * c - a) ^ 2 := by
  induction n generalizing a with
  | zero => simp [successMean]
  | succ n ih =>
    have e : (fun s : ℕ => (((s + 1 : ℕ) : ℝ) - a) ^ 2) = fun s : ℕ => ((s : ℝ) - (a - 1)) ^ 2 := by
      funext s; push_cast; ring
    simp only [successMean]
    rw [e, ih, ih]; push_cast; ring

/-- The third moment about any point `a`. `third_moment_ge` uses this identity under additional
bounds on `c` and `a`. -/
theorem successMean_cube (n : ℕ) (a : ℝ) :
    successMean c n (fun s => ((s : ℝ) - a) ^ 3) = n * c * (1 - c) * (1 - 2 * c) +
      3 * (n * c - a) * (n * c * (1 - c)) + (n * c - a) ^ 3 := by
  induction n generalizing a with
  | zero => simp [successMean]
  | succ n ih =>
    have e : (fun s : ℕ => (((s + 1 : ℕ) : ℝ) - a) ^ 3) = fun s : ℕ => ((s : ℝ) - (a - 1)) ^ 3 := by
      funext s; push_cast; ring
    simp only [successMean]
    rw [e, ih, ih]; push_cast; ring

theorem successMean_exp (n : ℕ) : successMean c n (fun s => exp s) = (1 - c + c * exp 1) ^ n := by
  induction n with
  | zero => simp [successMean]
  | succ n ih =>
    have e : (fun s : ℕ => exp ((s + 1 : ℕ) : ℝ)) = fun s : ℕ => exp 1 * exp s := by
      funext s; push_cast; rw [exp_add, mul_comm]
    simp only [successMean]
    rw [e, successMean_mul, ih]; ring

/-- The fifth moment is at most a multiple of the mean when the mean is bounded. -/
theorem successMean_fifth_le (h0 : 0 ≤ c) (h1 : c ≤ 1) (n : ℕ) :
    successMean c n (fun s => (s : ℝ) ^ 5) ≤ 240 * (n * c) * exp (2 * (n * c)) := by
  have hs : ∀ s : ℕ, (s : ℝ) ^ 5 ≤ 120 * exp s + (-120) := by
    intro s
    have h := sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) s) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    push_cast at h
    have p1 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have p2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
    have p3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
    have p4 : (0 : ℝ) ≤ (s : ℝ) ^ 4 := by positivity
    norm_num at h
    linarith
  have h2 := successMean_mono h0 h1 n hs
  rw [successMean_add n (fun s => 120 * exp s) (fun _ => -120), successMean_mul, successMean_const,
    successMean_exp] at h2
  have he : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
  have h3 : (1 - c + c * exp 1) ^ n ≤ exp (2 * (n * c)) := by
    have h4 : 1 - c + c * exp 1 ≤ exp (2 * c) := by
      have := add_one_le_exp (2 * c)
      nlinarith
    calc _ ≤ exp (2 * c) ^ n := pow_le_pow_left₀ (by have := exp_pos 1; nlinarith) h4 n
      _ = _ := by rw [← exp_nat_mul]; ring_nf
  have h5 : exp (2 * (n * c)) - 1 ≤ 2 * (n * c) * exp (2 * (n * c)) := by
    have h6 := add_one_le_exp (-(2 * (n * c)))
    have h7 := exp_pos (2 * (n * c))
    have h8 : exp (2 * (n * c)) * exp (-(2 * (n * c))) = 1 := by rw [← exp_add]; simp
    nlinarith
  linarith

theorem successMean_im (n : ℕ) (a θ : ℝ) :
    (((1 - c : ℝ) + (c : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n *
      Complex.exp ((a : ℂ) * Complex.I)).im = successMean c n fun s => sin (a + s * θ) := by
  induction n generalizing a with
  | zero => simp [successMean, Complex.exp_ofReal_mul_I_im]
  | succ n ih =>
    have e : (fun s : ℕ => sin (a + ((s + 1 : ℕ) : ℝ) * θ)) =
        fun s : ℕ => sin ((a + θ) + s * θ) := by
      funext s; push_cast; ring_nf
    simp only [successMean]
    rw [e, ← ih a, ← ih (a + θ), ← Complex.im_ofReal_mul, ← Complex.im_ofReal_mul, ← Complex.add_im]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add]
    ring

theorem integral_successMean {X : Type*} [MeasurableSpace X] {μ : Measure X} (n : ℕ)
    (F : ℕ → X → ℝ) (hF : ∀ s, Integrable (F s) μ) :
    Integrable (fun t => successMean c n fun s => F s t) μ ∧
      ∫ t, successMean c n (fun s => F s t) ∂μ = successMean c n fun s => ∫ t, F s t ∂μ := by
  induction n generalizing F with
  | zero => exact ⟨hF 0, rfl⟩
  | succ n ih =>
    obtain ⟨a1, a2⟩ := ih F hF
    obtain ⟨b1, b2⟩ := ih (fun s => F (s + 1)) fun s => hF (s + 1)
    simp only [successMean]
    refine ⟨(a1.const_mul _).add (b1.const_mul _), ?_⟩
    rw [integral_add (a1.const_mul _) (b1.const_mul _), integral_const_mul, integral_const_mul,
      a2, b2]

end HorizonLawUndefeatedHorseRaceBets
