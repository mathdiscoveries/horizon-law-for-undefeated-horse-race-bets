/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Binomial

/-!
# Three horses: integer functionals of the win counts

The probabilities of three horses are written `(1 - c) (1 - q)`, `(1 - c) q` and `c`. For integers
`j` and `k` the functional `j N_2 + k N_3` has the value `0`, `j` or `k` in one race. This file has
the mean, the variance and the third central moment of that value, and a bound for its
characteristic function.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {n : ℕ}

/-- The probabilities `(1 - c) (1 - q)`, `(1 - c) q`, `c` of three horses. -/
def tri (c q : ℝ) : Fin 3 → ℝ := ![(1 - c) * (1 - q), (1 - c) * q, c]

/-- The values `0`, `j`, `k` of the functional `j N_2 + k N_3` in one race. -/
def val (j k : ℤ) : Fin 3 → ℤ := ![0, j, k]

/-- The parameters of a triple `tri c q` of positive probabilities in decreasing order. -/
structure Sorted (c q : ℝ) : Prop where
  c_pos : 0 < c
  c_le : c ≤ 1 / 3
  q_le : q ≤ 1 / 2
  c_le_second : c ≤ (1 - c) * q

namespace Sorted

variable {c q : ℝ}

theorem q_pos (h : Sorted c q) : 0 < q := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.c_le_second
  by_contra hq
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - c) (not_lt.mp hq)
  linarith

theorem nonneg (h : Sorted c q) : ∀ i, 0 ≤ tri c q i := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have h5 : 0 ≤ (1 - c) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (1 - c) * q := mul_nonneg (by linarith) h3.le
  intro i
  fin_cases i
  · exact h5
  · exact h6
  · exact h1.le

theorem first_ge (h : Sorted c q) : 1 / 3 ≤ (1 - c) * (1 - q) := by
  have h2 := h.c_le
  have h4 := h.q_le
  nlinarith

end Sorted

theorem sum_tri (c q : ℝ) : ∑ i, tri c q i = 1 := by
  simp [tri, Fin.sum_univ_three]; ring

/-- The variance of `j N_2 + k N_3` in one race, with `K = k - j q`. -/
def triVar (c q J K : ℝ) : ℝ := c * (1 - c) * K ^ 2 + (1 - c) * (q * (1 - q)) * J ^ 2

/-- The third central moment of `j N_2 + k N_3` in one race, with `K = k - j q`. -/
def triThird (c q J K : ℝ) : ℝ :=
  c * (1 - c) * (1 - 2 * c) * K ^ 3 - 3 * (c * (1 - c)) * (q * (1 - q)) * K * J ^ 2 +
    (1 - c) * (q * (1 - q)) * (1 - 2 * q) * J ^ 3

theorem stepLaw_tri {c q : ℝ} (h : Sorted c q) (j k : ℤ) :
    StepLaw (tri c q) (val j k) (j * q + c * (k - j * q)) (triVar c q j (k - j * q))
      (triThird c q j (k - j * q)) (|(j : ℝ)| + |(k : ℝ)|) := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  refine ⟨h.nonneg, sum_tri c q, ?_, ?_, ?_, fun i => ?_⟩
  · simp [tri, val, Fin.sum_univ_three]; ring
  · simp [tri, val, Fin.sum_univ_three, triVar]; ring
  · simp [tri, val, Fin.sum_univ_three, triThird]; ring
  · have e : (j : ℝ) * q + c * (k - j * q) = (1 - c) * q * j + c * k := by ring
    rw [e]
    have b0 : 0 ≤ (1 - c) * q := mul_nonneg (by linarith) h3.le
    have b1 : (1 - c) * q ≤ 1 := by nlinarith
    have hj := abs_nonneg (j : ℝ)
    have hk := abs_nonneg (k : ℝ)
    have g : ∀ s : ℝ, ∀ x : ℝ, |s| ≤ 1 → |s * x| ≤ |x| := fun s x hs => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg x) hs
    fin_cases i
    · have e2 : ((val j k 0 : ℤ) : ℝ) - ((1 - c) * q * j + c * k) =
          (-((1 - c) * q)) * j + (-c) * k := by simp [val]; ring
      change |((val j k 0 : ℤ) : ℝ) - _| ≤ _
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add (g _ _ ?_) (g _ _ ?_)) <;> rw [abs_le] <;>
        constructor <;> linarith
    · have e2 : ((val j k 1 : ℤ) : ℝ) - ((1 - c) * q * j + c * k) =
          (1 - (1 - c) * q) * j + (-c) * k := by simp [val]; ring
      change |((val j k 1 : ℤ) : ℝ) - _| ≤ _
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add (g _ _ ?_) (g _ _ ?_)) <;> rw [abs_le] <;>
        constructor <;> linarith
    · have e2 : ((val j k 2 : ℤ) : ℝ) - ((1 - c) * q * j + c * k) =
          (-((1 - c) * q)) * j + (1 - c) * k := by simp [val]; ring
      change |((val j k 2 : ℤ) : ℝ) - _| ≤ _
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add (g _ _ ?_) (g _ _ ?_)) <;> rw [abs_le] <;>
        constructor <;> linarith

theorem charSum_tri (c q : ℝ) (j k : ℤ) (t : ℝ) :
    charSum (tri c q) (val j k) t = (((1 - c) * (1 - q) : ℝ) : ℂ) +
      (((1 - c) * q : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * t : ℝ) : ℂ) * Complex.I) +
      (c : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  simp [charSum, tri, val, Fin.sum_univ_three]

theorem normSq_three_point (a b c x y : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.exp ((x : ℂ) * Complex.I) +
      (c : ℂ) * Complex.exp ((y : ℂ) * Complex.I)‖ ^ 2 =
      (a + b + c) ^ 2 - 2 * (a * b * (1 - cos x) + a * c * (1 - cos y) +
        b * c * (1 - cos (x - y))) := by
  rw [Complex.sq_norm, Complex.normSq_apply, cos_sub]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination b ^ 2 * sin_sq_add_cos_sq x + c ^ 2 * sin_sq_add_cos_sq y

/-- The Gaussian-type bound for the characteristic function of three horses. -/
theorem norm_charSum_tri_le {c q : ℝ} (h : Sorted c q) (j k : ℤ) (t : ℝ) :
    ‖charSum (tri c q) (val j k) t‖ ≤
      exp (-(((1 - c) * q * (1 - cos (j * t)) + c * (1 - cos (k * t))) / 3)) := by
  refine norm_le_exp_of_sq ?_
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have ha := h.first_ge
  have hb : 0 ≤ (1 - c) * q := mul_nonneg (by linarith) h3.le
  have c1 : 0 ≤ 1 - cos (j * t) := by linarith [cos_le_one (j * t)]
  have c2 : 0 ≤ 1 - cos (k * t) := by linarith [cos_le_one (k * t)]
  have c3 : 0 ≤ 1 - cos (j * t - k * t) := by linarith [cos_le_one (j * t - k * t)]
  rw [charSum_tri, normSq_three_point]
  have e : ((1 - c) * (1 - q) + (1 - c) * q + c) ^ 2 = 1 := by ring
  rw [e]
  have m1 := mul_le_mul_of_nonneg_right ha (mul_nonneg hb c1)
  have m2 := mul_le_mul_of_nonneg_right ha (mul_nonneg h1.le c2)
  have m3 : 0 ≤ (1 - c) * q * c * (1 - cos (j * t - k * t)) := by positivity
  nlinarith

/-- The functional `j N_2 + k N_3` as an integer sum, for a median point. -/
theorem median_val {c q : ℝ} {x : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ tri c q i)
    (hx : IsMedianPoint n (tri c q) x) (j k : ℤ) :
    mass n (tri c q) {w | ⌊(j : ℝ) * x 1 + k * x 2⌋ < runSumInt (val j k) w} ≤ 1 / 2 ∧
    mass n (tri c q) {w | runSumInt (val j k) w < ⌊(j : ℝ) * x 1 + k * x 2⌋} ≤ 1 / 2 := by
  constructor
  · refine le_trans (mass_mono hp fun w hw => ?_) (hx fun i => ((val j k i : ℤ) : ℝ))
    have h1 : ∑ i, ((val j k i : ℤ) : ℝ) * x i = (j : ℝ) * x 1 + k * x 2 := by
      simp [val, Fin.sum_univ_three]
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [h1, ← runSumInt_cast]
    exact Int.floor_lt.mp hw
  · refine le_trans (mass_mono hp fun w hw => ?_) (hx fun i => -((val j k i : ℤ) : ℝ))
    have h1 : ∑ i, -((val j k i : ℤ) : ℝ) * x i = -((j : ℝ) * x 1 + k * x 2) := by
      simp [val, Fin.sum_univ_three]
    have h2 : runSum (fun i => -((val j k i : ℤ) : ℝ)) w = -(runSumInt (val j k) w : ℝ) := by
      rw [runSumInt_cast]; simp [runSum]
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [h1, h2, neg_lt_neg_iff]
    have h3 : (runSumInt (val j k) w : ℝ) < ⌊(j : ℝ) * x 1 + k * x 2⌋ := by exact_mod_cast hw
    exact lt_of_lt_of_le h3 (Int.floor_le _)

/-- The coordinates of a median point are medians of the coordinates of the win counts. -/
theorem median_ind {m : ℕ} {p x : Fin m → ℝ} (hx : IsMedianPoint n p x) (i : Fin m) :
    mass n p {w | x i < (runSumInt (ind i) w : ℝ)} ≤ 1 / 2 ∧
    mass n p {w | (runSumInt (ind i) w : ℝ) < x i} ≤ 1 / 2 := by
  constructor
  · refine le_trans (le_of_eq ?_) (hx fun a => ((ind i a : ℤ) : ℝ))
    simp only [runSumInt_cast]
    simp [ind]
  · refine le_trans (le_of_eq ?_) (hx fun a => -((ind i a : ℤ) : ℝ))
    simp only [runSumInt_cast]
    have h2 : ∀ w : Fin n → Fin m, runSum (fun a => -((ind i a : ℤ) : ℝ)) w =
        -runSum (fun a => ((ind i a : ℤ) : ℝ)) w := fun w => by simp [runSum]
    have h3 : ∑ a, -((ind i a : ℤ) : ℝ) * x a = -x i := by simp [ind]
    simp only [h2, h3, neg_lt_neg_iff]

/-- How the median property enters the expansions: the sign difference is small. -/
theorem abs_sign_le_atom {m : ℕ} {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) {l : Fin m → ℤ} {k : ℤ}
    (hU : mass n p {w | k < runSumInt l w} ≤ 1 / 2)
    (hD : mass n p {w | runSumInt l w < k} ≤ 1 / 2) :
    |mass n p {w | k < runSumInt l w} - mass n p {w | runSumInt l w < k}| ≤
      mass n p {w | runSumInt l w = k} := by
  have := mass_trichotomy (n := n) h1 l k
  rw [abs_le]
  constructor <;> linarith

end HorizonLawUndefeatedHorseRaceBets
