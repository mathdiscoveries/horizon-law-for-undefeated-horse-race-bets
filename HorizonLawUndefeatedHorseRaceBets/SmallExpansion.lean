/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.BinomialMean
public import HorizonLawUndefeatedHorseRaceBets.SignIntegral
public import HorizonLawUndefeatedHorseRaceBets.Triple
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The sign expansion when the rarest horse wins rarely

For `Sorted c q`, `n ≥ 2` and `W = n q (1 - q) ≥ 1`, let `L = N_2 + r N_3`. The difference
`P(L > k) - P(L < k)` is approximated by the mean over `N_3` of
`gaussSign ((n q + (r - q) N_3 - k) / √W) / π`. When the expected number `n c` of wins of the rarest
horse is bounded, the error is `O(1 / √W)`, uniformly in the integers `r` and `k`.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real MeasureTheory

variable {n : ℕ}

theorem norm_exp_sub_quadratic_le (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - (1 + y * Complex.I - y ^ 2 / 2)‖ ≤ 2 * |y| ^ 3 := by
  have h1 := abs_sin_sub_self_le y
  have h2 : |cos y - (1 - y ^ 2 / 2)| ≤ |y| ^ 3 := by
    have g1 := one_sub_sq_div_two_le_cos (x := y)
    rw [abs_of_nonneg (by linarith)]
    rcases le_or_gt |y| 1 with h | h
    · have g2 := (abs_le.mp (cos_bound h)).2
      have g3 : |y| ^ 4 ≤ |y| ^ 3 := pow_le_pow_of_le_one (abs_nonneg y) h (by norm_num)
      have g4 : 0 ≤ |y| ^ 4 := by positivity
      linarith
    · have g2 := cos_le_one y
      have g3 : |y| ^ 2 ≤ |y| ^ 3 := pow_le_pow_right₀ h.le (by norm_num)
      rw [sq_abs] at g3
      have := sq_nonneg y
      linarith
  have e : Complex.exp ((y : ℂ) * Complex.I) - (1 + y * Complex.I - y ^ 2 / 2) =
      ((cos y - (1 - y ^ 2 / 2) : ℝ) : ℂ) + ((sin y - y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_eq_abs,
    norm_eq_abs]
  linarith

/-- One race between two horses, compared with a Gaussian variable of the same variance. -/
theorem norm_two_point_sub_gauss_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {t : ℝ} (ht : |t| ≤ π) :
    ‖((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I) -
      (exp (-(q * (1 - q) * t ^ 2 / 2)) : ℂ) * Complex.exp (((q * t : ℝ) : ℂ) * Complex.I)‖ ≤
      3 * (q * (1 - q)) * |t| ^ 3 := by
  set w := q * (1 - q) with hw
  have hw0 : 0 ≤ w := mul_nonneg h0 (by linarith)
  have hw1 : w ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hu : ‖Complex.exp (((q * t : ℝ) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have e : ((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I) -
      (exp (-(w * t ^ 2 / 2)) : ℂ) * Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) *
      (((1 - q : ℝ) : ℂ) * (Complex.exp (((-(q * t) : ℝ) : ℂ) * Complex.I) -
          (1 + ((-(q * t) : ℝ) : ℂ) * Complex.I - ((-(q * t) : ℝ) : ℂ) ^ 2 / 2)) +
        (q : ℂ) * (Complex.exp ((((1 - q) * t : ℝ) : ℂ) * Complex.I) -
          (1 + (((1 - q) * t : ℝ) : ℂ) * Complex.I - (((1 - q) * t : ℝ) : ℂ) ^ 2 / 2)) -
        ((exp (-(w * t ^ 2 / 2)) - (1 - w * t ^ 2 / 2) : ℝ) : ℂ)) := by
    have e1 : Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(q * t) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have e2 : Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((1 - q) * t : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e2]
    simp only [hw]
    push_cast at e1 ⊢
    linear_combination (-(1 - (q : ℂ))) * e1
  rw [e, norm_mul, hu, one_mul]
  have b1 := norm_exp_sub_quadratic_le (-(q * t))
  have b2 := norm_exp_sub_quadratic_le ((1 - q) * t)
  have b3 : |exp (-(w * t ^ 2 / 2)) - (1 - w * t ^ 2 / 2)| ≤ w * |t| ^ 3 := by
    set z := w * t ^ 2 / 2 with hz
    have hz0 : 0 ≤ z := by positivity
    have g1 := add_one_le_exp (-z)
    have g2 : exp (-z) ≤ 1 - z + z ^ 2 := by
      have g3 := add_one_le_exp z
      have g4 : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
      have g5 := exp_pos (-z)
      have g6 : exp (-z) * (z + 1) ≤ 1 := (mul_le_mul_of_nonneg_left g3 g5.le).trans g4.le
      have g7 : 1 ≤ (1 - z + z ^ 2) * (z + 1) := by nlinarith [pow_nonneg hz0 3]
      exact le_of_mul_le_mul_right (g6.trans g7) (by linarith)
    have g8 : z ^ 2 ≤ w * |t| ^ 3 := by
      have g9 : z ^ 2 = w * |t| ^ 3 * (w * |t| / 4) := by
        rw [hz, ← sq_abs t]; ring
      rw [g9]
      refine mul_le_of_le_one_right (by positivity) ?_
      have : w * |t| ≤ 1 / 4 * 4 := mul_le_mul hw1 (ht.trans pi_lt_four.le) (abs_nonneg _)
        (by norm_num)
      linarith
    rw [abs_le]; constructor <;> linarith
  rw [abs_neg, abs_mul, abs_of_nonneg h0] at b1
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q)] at b2
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, norm_eq_abs]
  refine (add_le_add (norm_add_le _ _) b3).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
  have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 - q)
  have c2 := mul_le_mul_of_nonneg_left b2 h0
  have c3 : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith
  have c4 : 0 ≤ w * |t| ^ 3 := by positivity
  calc _ ≤ (1 - q) * (2 * (q * |t|) ^ 3) + q * (2 * ((1 - q) * |t|) ^ 3) + w * |t| ^ 3 := by
        linarith
    _ = 2 * (w * |t| ^ 3) * (q ^ 2 + (1 - q) ^ 2) + w * |t| ^ 3 := by rw [hw]; ring
    _ ≤ 2 * (w * |t| ^ 3) * 1 + w * |t| ^ 3 := by gcongr
    _ = _ := by ring

/-- The characteristic function of one race in the comparison law. -/
def mixed (c q : ℝ) (r : ℤ) (t : ℝ) : ℂ :=
  (exp (-(q * (1 - q) * t ^ 2 / 2)) : ℂ) * Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) *
    ((1 - c : ℝ) + (c : ℝ) * Complex.exp ((((r - q) * t : ℝ) : ℂ) * Complex.I))

theorem norm_charSum_sub_mixed_le {c q : ℝ} (h : Sorted c q) (r : ℤ) {t : ℝ} (ht : |t| ≤ π) :
    ‖charSum (tri c q) (val 1 r) t - mixed c q r t‖ ≤
      3 * (q * (1 - q)) * |t| ^ 3 + c * (q * (1 - q) * t ^ 2 / 2) := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  set w := q * (1 - q) with hw
  have hw0 : 0 ≤ w := mul_nonneg h3.le (by linarith)
  have hb := norm_two_point_sub_gauss_le h3.le (by linarith) ht
  rw [← hw] at hb
  have e : charSum (tri c q) (val 1 r) t - mixed c q r t =
      ((1 - c : ℝ) : ℂ) * (((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I) -
        (exp (-(w * t ^ 2 / 2)) : ℂ) * Complex.exp (((q * t : ℝ) : ℂ) * Complex.I)) +
      (c : ℂ) * (((1 - exp (-(w * t ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.exp (((r * t : ℝ) : ℂ) * Complex.I)) := by
    have e1 : Complex.exp (((r * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((r - q) * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [charSum_tri, mixed, ← hw, e1, Int.cast_one, one_mul]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hb
  · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_pos h1]
    have g1 := add_one_le_exp (-(w * t ^ 2 / 2))
    have g2 : exp (-(w * t ^ 2 / 2)) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ w * t ^ 2 / 2 := by positivity
      linarith)
    rw [abs_of_nonneg (by linarith)]
    gcongr
    linarith

theorem norm_charSum_one_le {c q : ℝ} (h : Sorted c q) (r : ℤ) {t : ℝ} (ht : |t| ≤ π) :
    ‖charSum (tri c q) (val 1 r) t‖ ≤ exp (-(q * (1 - q) * t ^ 2 / 36)) := by
  refine (norm_charSum_tri_le h 1 r t).trans (exp_le_exp.mpr ?_)
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have g1 := one_sub_cos_ge ht
  have g2 : 0 ≤ c * (1 - cos (r * t)) := mul_nonneg h1.le (by linarith [cos_le_one (r * t)])
  have g3 : 2 / 3 * q * (t ^ 2 / 8) ≤ (1 - c) * q * (1 - cos t) :=
    mul_le_mul (by nlinarith) g1 (by positivity) (mul_nonneg (by linarith) h3.le)
  have g4 : 0 ≤ q ^ 2 * t ^ 2 := by positivity
  rw [Int.cast_one, one_mul]
  nlinarith

theorem norm_mixed_le {c q : ℝ} (h : Sorted c q) (r : ℤ) (t : ℝ) :
    ‖mixed c q r t‖ ≤ exp (-(q * (1 - q) * t ^ 2 / 2)) := by
  have h1 := h.c_pos
  have h2 := h.c_le
  rw [mixed, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    norm_of_nonneg (exp_pos _).le]
  refine mul_le_of_le_one_right (exp_pos _).le ((norm_add_le _ _).trans (le_of_eq ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, norm_eq_abs,
    norm_eq_abs, abs_of_pos h1, abs_of_nonneg (by linarith)]
  ring

/-- The integrand whose integral over the real line is, for `n q (1 - q) > 0`, twice the binomial
mean of `gaussSign` at the scaled shifts (`integral_mixedKernel`). -/
def mixedKernel (n : ℕ) (c q : ℝ) (r k : ℤ) (t : ℝ) : ℝ :=
  successMean c n fun s => 2 * (exp (-(n * (q * (1 - q)) / 2) * t ^ 2) *
    (sin ((n * q + (r - q) * s - k) * t) / t))

theorem mixedKernel_eq (c q : ℝ) (r k : ℤ) (t : ℝ) :
    mixedKernel n c q r k t =
      (mixed c q r t ^ n * Complex.exp (((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I)).im * (2 / t) := by
  have e : mixed c q r t ^ n * Complex.exp (((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      ((exp (-(n * (q * (1 - q)) / 2) * t ^ 2) : ℝ) : ℂ) *
      (((1 - c : ℝ) + (c : ℝ) * Complex.exp ((((r - q) * t : ℝ) : ℂ) * Complex.I)) ^ n *
      Complex.exp ((((n * q - k) * t : ℝ) : ℂ) * Complex.I)) := by
    have e1 : ((exp (-(n * (q * (1 - q)) / 2) * t ^ 2) : ℝ) : ℂ) =
        (exp (-(q * (1 - q) * t ^ 2 / 2)) : ℂ) ^ n := by
      rw [← Complex.ofReal_pow, ← exp_nat_mul]; congr 2; ring
    have e2 : Complex.exp ((((n * q - k) * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((q * t : ℝ) : ℂ) * Complex.I) ^ n *
          Complex.exp (((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [mixed, mul_pow, mul_pow, e1, e2]; ring
  rw [e, Complex.im_ofReal_mul, successMean_im, mixedKernel]
  have e3 : (fun s : ℕ => 2 * (exp (-(n * (q * (1 - q)) / 2) * t ^ 2) *
      (sin ((n * q + (r - q) * s - k) * t) / t))) = fun s : ℕ =>
      (exp (-(n * (q * (1 - q)) / 2) * t ^ 2) * (2 / t)) *
        sin ((n * q - k) * t + s * ((r - q) * t)) := by
    funext s
    rw [show (n * q + (r - q) * s - k) * t = (n * q - k) * t + s * ((r - q) * t) by ring]
    ring
  rw [e3, successMean_mul]; ring

theorem integral_mixedKernel {c q : ℝ} (hW : 0 < n * (q * (1 - q))) (r k : ℤ) :
    Integrable (mixedKernel n c q r k) ∧ ∫ t, mixedKernel n c q r k t =
      2 * successMean c n fun s =>
        gaussSign ((n * q + (r - q) * s - k) / √(n * (q * (1 - q)))) := by
  have h := integral_successMean (c := c) (μ := volume) n (fun s t =>
    2 * (exp (-(n * (q * (1 - q)) / 2) * t ^ 2) * (sin ((n * q + (r - q) * s - k) * t) / t)))
    fun s => (integrable_gaussSign (by positivity) _).const_mul 2
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← successMean_mul]
  congr 1
  funext s
  rw [integral_const_mul, integral_sin_gauss hW]

/-- The expansion of the sign difference, and the bound for one value. -/
theorem small_expansion (n : ℕ) (c q : ℝ) (r k : ℤ) (h : Sorted c q) (hn : 2 ≤ n)
    (hW : 1 ≤ n * (q * (1 - q))) :
    |2 * π * (mass n (tri c q) {w | k < runSumInt (val 1 r) w} -
        mass n (tri c q) {w | runSumInt (val 1 r) w < k}) -
      2 * successMean c n fun s => gaussSign ((n * q + (r - q) * s - k) / √(n * (q * (1 - q))))| ≤
      24 * (900 + n * c) / √(n * (q * (1 - q))) ∧
    2 * π * mass n (tri c q) {w | runSumInt (val 1 r) w = k} ≤ 12 / √(n * (q * (1 - q))) := by
  have h1 := h.c_pos
  have h2 := h.c_le
  have h3 := h.q_pos
  have h4 := h.q_le
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  have hpi4 := pi_lt_four
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set w := q * (1 - q) with hw
  set W := (n : ℝ) * w with hWdef
  have hw0 : 0 < w := mul_pos h3 (by linarith)
  have hw1 : w ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hWpos : 0 < W := by linarith
  have hs : 0 < √W := sqrt_pos.mpr hWpos
  have hF : ∀ t : ℝ, |t| ≤ π → ‖osc n (tri c q) (val 1 r) k t‖ ≤ exp (-(W * t ^ 2 / 36)) := by
    intro t ht
    rw [osc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_charSum_one_le h r ht) n).trans (le_of_eq ?_)
    rw [← exp_nat_mul, ← hw, hWdef]; ring_nf
  constructor
  · obtain ⟨s1, s2⟩ := sign_formula (n := n) (tri c q) (val 1 r) k
    obtain ⟨m1, m2⟩ := integral_mixedKernel (n := n) (c := c) hWpos r k
    rw [← s2, ← m2]
    have hb : ∀ t, t ≠ 0 → |signKernel n (tri c q) (val 1 r) k t - mixedKernel n c q r k t| ≤
        (900 + n * c) * exp (-(W / 144) * t ^ 2) + (Set.Ioc (-π) π).indicator (fun _ => 0) t := by
      intro t ht0
      rw [Set.indicator_zero, add_zero, mixedKernel_eq]
      set z : ℂ := Complex.exp (((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I) with hz
      have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have htpos : 0 < |t| := abs_pos.mpr ht0
      have hWt : 0 ≤ W * t ^ 2 := by positivity
      have hE : 0 < exp (-(W / 144) * t ^ 2) := exp_pos _
      have hlam : 0 < (n : ℝ) * c := by positivity
      have hG : ‖mixed c q r t ^ n * z‖ ≤ exp (-(W / 144) * t ^ 2) := by
        rw [norm_mul, hzn, mul_one, norm_pow]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mixed_le h r t) n).trans ?_
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        rw [← hw]
        have : (n : ℝ) * -(w * t ^ 2 / 2) = -(W * t ^ 2 / 2) := by rw [hWdef]; ring
        rw [this]; linarith
      by_cases hmem : t ∈ Set.Ioc (-π) π
      · have ht : |t| ≤ π := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
        rw [signKernel, Set.indicator_of_mem hmem]
        have e0 : osc n (tri c q) (val 1 r) k t = charSum (tri c q) (val 1 r) t ^ n * z := by
          rw [osc, hz]
        set F := osc n (tri c q) (val 1 r) k t with hFdef
        set G := mixed c q r t ^ n * z with hGdef
        have hFG : ‖F - G‖ * (2 / |t|) ≤ (864 + n * c) * exp (-(W / 144) * t ^ 2) := by
          have g1 : ‖F - G‖ ≤ n * exp (-(w * t ^ 2 / 36)) ^ (n - 1) *
              (3 * w * |t| ^ 3 + c * (w * t ^ 2 / 2)) := by
            rw [e0, hGdef, ← sub_mul, norm_mul, hzn, mul_one]
            refine (norm_pow_sub_pow_le (norm_charSum_one_le h r ht) ((norm_mixed_le h r t).trans
              (exp_le_exp.mpr ?_)) n).trans ?_
            · have : 0 ≤ w * t ^ 2 := by positivity
              linarith
            · exact mul_le_mul_of_nonneg_left (norm_charSum_sub_mixed_le h r ht) (by positivity)
          have g2 : exp (-(w * t ^ 2 / 36)) ^ (n - 1) ≤ exp (-(W / 72) * t ^ 2) := by
            rw [← exp_nat_mul]
            apply exp_le_exp.mpr
            have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            rw [this, hWdef]
            have : 0 ≤ w * t ^ 2 := by positivity
            nlinarith
          have g3 : exp (-(W / 72) * t ^ 2) =
              exp (-(W / 144) * t ^ 2) * exp (-(W / 144) * t ^ 2) := by
            rw [← exp_add]; congr 1; ring
          have g4 : W * t ^ 2 * exp (-(W / 144) * t ^ 2) ≤ 144 := by
            have a1 := add_one_le_exp (W / 144 * t ^ 2)
            have a2 : exp (W / 144 * t ^ 2) * exp (-(W / 144) * t ^ 2) = 1 := by
              rw [← exp_add]; simp
            nlinarith
          have g5 : exp (-(W / 144) * t ^ 2) ≤ 1 := exp_le_one_iff.mpr (by
            have : 0 ≤ W / 144 * t ^ 2 := by positivity
            linarith)
          have g6 : w * |t| ≤ 1 := by
            calc w * |t| ≤ 1 / 4 * 4 := mul_le_mul hw1 (by linarith) htpos.le (by norm_num)
              _ = 1 := by norm_num
          calc ‖F - G‖ * (2 / |t|) ≤ n * exp (-(W / 72) * t ^ 2) *
                (3 * w * |t| ^ 3 + c * (w * t ^ 2 / 2)) * (2 / |t|) := by
                refine mul_le_mul_of_nonneg_right (g1.trans ?_) (by positivity)
                gcongr
            _ = 6 * (W * t ^ 2 * exp (-(W / 144) * t ^ 2)) * exp (-(W / 144) * t ^ 2) +
                (n * c) * (w * |t|) * exp (-(W / 144) * t ^ 2) * exp (-(W / 144) * t ^ 2) := by
                rw [g3, ← sq_abs t, hWdef]; field_simp; ring
            _ ≤ 6 * 144 * exp (-(W / 144) * t ^ 2) +
                (n * c) * 1 * 1 * exp (-(W / 144) * t ^ 2) := by gcongr
            _ = _ := by ring
        have e1 : F.im * cotHalf t - G.im * (2 / t) =
            F.im * (cotHalf t - 2 / t) + (F - G).im * (2 / t) := by
          rw [Complex.sub_im]; ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_two]
        have b1 : |F.im| * |cotHalf t - 2 / t| ≤ exp (-(W / 144) * t ^ 2) * 1 := by
          refine mul_le_mul ((Complex.abs_im_le_norm F).trans ((hF t ht).trans
            (exp_le_exp.mpr (by linarith)))) ((abs_cotHalf_sub_le ht0 ht).trans (by linarith))
            (abs_nonneg _) hE.le
        have b2 : |(F - G).im| * (2 / |t|) ≤ ‖F - G‖ * (2 / |t|) :=
          mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
        linarith
      · have ht : π ≤ |t| := by
          by_contra hcon
          have := abs_lt.mp (not_le.mp hcon)
          exact hmem ⟨this.1, this.2.le⟩
        rw [signKernel, Set.indicator_of_notMem hmem, zero_sub, abs_neg, abs_mul, abs_div, abs_two]
        have b1 : 2 / |t| ≤ 1 := by rw [div_le_one htpos]; linarith
        calc _ ≤ exp (-(W / 144) * t ^ 2) * 1 :=
              mul_le_mul ((Complex.abs_im_le_norm _).trans hG) b1 (by positivity) hE.le
          _ ≤ _ := by nlinarith
    refine (abs_integral_sub_le s1 m1 (by positivity) hb).trans ?_
    rw [mul_zero, add_zero]
    have g1 : √(π / (W / 144)) ≤ 24 / √W := by
      rw [show 24 / √W = √((24 / √W) ^ 2) from (sqrt_sq (by positivity)).symm]
      apply sqrt_le_sqrt
      rw [div_pow, sq_sqrt hWpos.le, div_div_eq_mul_div]
      gcongr
      linarith
    calc _ ≤ (900 + n * c) * (24 / √W) := by gcongr
      _ = _ := by ring
  · obtain ⟨s1, s2⟩ := atom_formula (n := n) (tri c q) (val 1 r) k
    rw [← s2]
    refine (le_abs_self _).trans ?_
    have hb : (0 : ℝ) < W / 36 := by positivity
    change ‖(_ : ℝ)‖ ≤ _
    refine (norm_integral_le_of_norm_le (integrable_gauss hb) (ae_of_all _ fun t => ?_)).trans ?_
    · by_cases hmem : t ∈ Set.Ioc (-π) π
      · rw [atomKernel, Set.indicator_of_mem hmem]
        refine (Complex.abs_re_le_norm _).trans ((hF t (abs_le.mpr ⟨hmem.1.le, hmem.2⟩)).trans
          (le_of_eq ?_))
        congr 1; ring
      · rw [atomKernel, Set.indicator_of_notMem hmem, norm_zero]; exact (exp_pos _).le
    · rw [integral_gaussian, show 12 / √W = √((12 / √W) ^ 2) from (sqrt_sq (by positivity)).symm]
      apply sqrt_le_sqrt
      rw [div_pow, sq_sqrt hWpos.le, div_div_eq_mul_div]
      gcongr
      linarith

end HorizonLawUndefeatedHorseRaceBets
