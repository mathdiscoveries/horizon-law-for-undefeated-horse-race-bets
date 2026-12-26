/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.OneRace

/-!
# A uniform expansion for integer sums

For an integer-valued sum `L` over `n` races with variance `V = n v` and an integer `k`, this file
gives `P(L > k) - P(L < k)` and `P(L = k)` up to an absolute constant times `G ^ 3 B ^ 2 / V + e`.
Here `B ≥ 1` bounds the distance of a step from its mean, `B ^ 2 ≤ V`, the distance of `k` from the
mean of `L` is at most `G B` with `G ≥ 1`, and `e ≥ 0` is the error allowed in the tail bound for
the characteristic function (`TailBound`). The binomial expansion of Lemma 4 of the written proof is
the case of an indicator.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open MeasureTheory Real

variable {m n : ℕ}

theorem approx_im (V d K t : ℝ) :
    (approx V d K t).im = exp (-(V * t ^ 2 / 2)) * sin (d * t - K * t ^ 3 / 6) := by
  rw [approx, Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

theorem approx_re (V d K t : ℝ) :
    (approx V d K t).re = exp (-(V * t ^ 2 / 2)) * cos (d * t - K * t ^ 3 / 6) := by
  rw [approx, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- The main term of the sign kernel. -/
def signMain (V d K t : ℝ) : ℝ := 2 * (d - K * t ^ 2 / 6) * exp (-(V * t ^ 2 / 2))

/-- The common error envelope. -/
def envelope (V t : ℝ) : ℝ := (1 + V * t ^ 2) ^ 4 * exp (-(V * t ^ 2 / 200))

/-- The hypotheses shared by the pointwise bounds: scales `1 ≤ B ≤ s` with `V = s ^ 2`, a factor
`G ≥ 1`, a centring error `|d| ≤ G B`, and a third cumulant `|K| ≤ B V`. -/
structure Scales (V s B G d K : ℝ) : Prop where
  one_le_B : 1 ≤ B
  B_le_s : B ≤ s
  V_eq : V = s ^ 2
  one_le_G : 1 ≤ G
  abs_d : |d| ≤ G * B
  abs_K : |K| ≤ B * V

namespace Scales

variable {V s B G d K : ℝ}

theorem s_pos (h : Scales V s B G d K) : 0 < s := by linarith [h.one_le_B, h.B_le_s]

/-- With `x = s |t|` the phase is at most `G B |t| (1 + x ^ 2)`. -/
theorem abs_phase_le (h : Scales V s B G d K) (t : ℝ) :
    |d * t - K * t ^ 3 / 6| ≤ G * B * |t| * (1 + V * t ^ 2) := by
  have hB := h.one_le_B
  have hG := h.one_le_G
  have hV : 0 ≤ V := by rw [h.V_eq]; positivity
  have h1 : |d * t| ≤ G * B * |t| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h.abs_d (abs_nonneg t)
  have h2 : |K * t ^ 3 / 6| ≤ B * V * |t| ^ 3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have := mul_le_mul_of_nonneg_right h.abs_K (pow_nonneg (abs_nonneg t) 3)
    have h3 : 0 ≤ B * V * |t| ^ 3 := by positivity
    have h4 : 0 ≤ |K| * |t| ^ 3 := by positivity
    linarith
  have h3 : B * V * |t| ^ 3 ≤ G * (B * V * |t| ^ 3) :=
    le_mul_of_one_le_left (by positivity) hG
  calc _ ≤ |d * t| + |K * t ^ 3 / 6| := abs_sub _ _
    _ ≤ G * B * |t| + G * (B * V * |t| ^ 3) := by linarith
    _ = G * B * |t| * (1 + V * |t| ^ 2) := by ring
    _ = _ := by rw [sq_abs]

theorem abs_main_le (h : Scales V s B G d K) (t : ℝ) :
    |signMain V d K t| ≤ 2 * (G * B * (1 + V * t ^ 2)) * exp (-(V * t ^ 2 / 2)) := by
  have hB := h.one_le_B
  have hG := h.one_le_G
  have hV : 0 ≤ V := by rw [h.V_eq]; positivity
  have h1 : |d - K * t ^ 2 / 6| ≤ G * B * (1 + V * t ^ 2) := by
    have h2 : |K * t ^ 2 / 6| ≤ B * V * t ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have := mul_le_mul_of_nonneg_right h.abs_K (sq_nonneg t)
      have h4 : 0 ≤ |K| * t ^ 2 := by positivity
      linarith
    have h3 : B * V * t ^ 2 ≤ G * (B * V * t ^ 2) := le_mul_of_one_le_left (by positivity) hG
    calc _ ≤ |d| + |K * t ^ 2 / 6| := abs_sub _ _
      _ ≤ G * B + G * (B * V * t ^ 2) := by linarith [h.abs_d]
      _ = _ := by ring
  rw [signMain, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_two]
  gcongr

/-- Powers of `x = s |t|` against powers of `1 + x ^ 2`. -/
theorem pow_facts (x : ℝ) (hx : 0 ≤ x) :
    x ^ 3 ≤ (1 + x ^ 2) ^ 4 ∧ x ^ 2 * (1 + x ^ 2) ^ 3 ≤ (1 + x ^ 2) ^ 4 ∧
      x ^ 2 * (1 + x ^ 2) ≤ (1 + x ^ 2) ^ 4 ∧ x ^ 2 ≤ (1 + x ^ 2) ^ 4 ∧
      x ^ 4 ≤ (1 + x ^ 2) ^ 4 ∧ x ^ 2 * (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 4 := by
  have h0 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : 1 ≤ 1 + x ^ 2 := by linarith
  have h2 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
  have h3 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have m1 : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have m2 : (1 + x ^ 2) ^ 3 ≤ (1 + x ^ 2) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have m3 : (1 + x ^ 2) ≤ (1 + x ^ 2) ^ 4 := le_self_pow₀ h1 (by norm_num)
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_⟩
  · calc x ^ 3 ≤ (1 + x ^ 2) ^ 3 := pow_le_pow_left₀ hx h3 3
      _ ≤ _ := m2
  · calc _ ≤ (1 + x ^ 2) * (1 + x ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  · calc _ ≤ (1 + x ^ 2) * (1 + x ^ 2) := by gcongr
      _ = (1 + x ^ 2) ^ 2 := by ring
      _ ≤ _ := m1
  · exact pow_le_pow_left₀ hx h3 4
  · calc _ ≤ (1 + x ^ 2) * (1 + x ^ 2) ^ 2 := by gcongr
      _ = (1 + x ^ 2) ^ 3 := by ring
      _ ≤ _ := m2

/-- The decay coefficients `1 / 2` and `1 / 4` are both at least `1 / 200`. -/
theorem exp_le_envelope_exp {V : ℝ} (hV : 0 ≤ V) (t : ℝ) :
    exp (-(V * t ^ 2 / 2)) ≤ exp (-(V * t ^ 2 / 200)) ∧
      exp (-(V * t ^ 2 / 4)) ≤ exp (-(V * t ^ 2 / 200)) := by
  have : 0 ≤ V * t ^ 2 := by positivity
  constructor <;> exact exp_le_exp.mpr (by linarith)

/-- The comparison of the sign kernel with its main term near zero. -/
theorem near_sign (h : Scales V s B G d K) {z : ℂ} {t : ℝ} (ht0 : t ≠ 0) (htpi : |t| ≤ π)
    (hz : ‖z - approx V d K t‖ ≤ 2 * (B ^ 2 * V * t ^ 4) * exp (-(V * t ^ 2 / 4))) :
    |z.im * cotHalf t - signMain V d K t| ≤ 7 * (G ^ 3 * (B ^ 2 / s)) * envelope V t := by
  have hB := h.one_le_B
  have hG := h.one_le_G
  have hs := h.s_pos
  have hBs := h.B_le_s
  have hV : 0 ≤ V := by rw [h.V_eq]; positivity
  have hy : 0 < |t| := abs_pos.mpr ht0
  set y := |t| with hydef
  set x := s * y with hx
  have hx0 : 0 ≤ x := by positivity
  have hyx : y = x / s := by rw [hx]; field_simp
  have ht2 : t ^ 2 = y ^ 2 := (sq_abs t).symm
  have ht4 : t ^ 4 = y ^ 4 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = _ := by rw [ht2]; ring
  have hu : V * t ^ 2 = x ^ 2 := by rw [ht2, h.V_eq, hx]; ring
  obtain ⟨e1, e2⟩ := exp_le_envelope_exp hV t
  set E := exp (-(V * t ^ 2 / 200)) with hE
  have hE0 : 0 < E := exp_pos _
  set th := d * t - K * t ^ 3 / 6 with hth
  have hthle : |th| ≤ G * B * y * (1 + x ^ 2) := by
    have := h.abs_phase_le t
    rwa [hu] at this
  -- the three contributions
  have c1 : |(z.im - (approx V d K t).im) * cotHalf t| ≤ 4 * (B ^ 2 / s) * x ^ 3 * E := by
    rw [abs_mul]
    have h1 : |z.im - (approx V d K t).im| ≤ 2 * (B ^ 2 * V * y ^ 4) * E := by
      rw [← Complex.sub_im]
      refine (Complex.abs_im_le_norm _).trans (hz.trans ?_)
      rw [ht4]
      gcongr
    calc _ ≤ 2 * (B ^ 2 * V * y ^ 4) * E * (2 / y) := by
          gcongr
          exact abs_cotHalf_le ht0 htpi
      _ = _ := by rw [h.V_eq, hx]; field_simp; ring
  have c2 : |(approx V d K t).im * cotHalf t - exp (-(V * t ^ 2 / 2)) * th * cotHalf t| ≤
      2 * (G ^ 3 * (B ^ 2 / s)) * (x ^ 2 * (1 + x ^ 2) ^ 3) * E := by
    rw [approx_im, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have h1 := abs_sin_sub_self_le th
    calc _ ≤ E * (G * B * y * (1 + x ^ 2)) ^ 3 * (2 / y) := by
          gcongr
          · exact h1.trans (pow_le_pow_left₀ (abs_nonneg _) hthle 3)
          · exact abs_cotHalf_le ht0 htpi
      _ = 2 * (G ^ 3 * (B ^ 2 / s * (B / s))) * (x ^ 2 * (1 + x ^ 2) ^ 3) * E := by
          rw [hyx]
          by_cases hx' : x = 0
          · rw [hx'] at hyx; simp at hyx; exact absurd hyx hy.ne'
          · field_simp
      _ ≤ 2 * (G ^ 3 * (B ^ 2 / s * 1)) * (x ^ 2 * (1 + x ^ 2) ^ 3) * E := by
          gcongr
          rw [div_le_one hs]; exact hBs
      _ = _ := by ring
  have c3 : |exp (-(V * t ^ 2 / 2)) * th * cotHalf t - signMain V d K t| ≤
      G ^ 3 * (B ^ 2 / s) * (x ^ 2 * (1 + x ^ 2)) * E := by
    have h1 : signMain V d K t = exp (-(V * t ^ 2 / 2)) * th * (2 / t) := by
      rw [signMain, hth]; field_simp
    rw [h1, ← mul_sub, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hG3 : G ≤ G ^ 3 := le_self_pow₀ hG (by norm_num)
    have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB (by norm_num)
    have hs1 : 1 ≤ s := hB.trans hBs
    calc _ ≤ E * (G * B * y * (1 + x ^ 2)) * (y / 4) := by
          gcongr
          exact abs_cotHalf_sub_le ht0 htpi
      _ = G * (B / s * (1 / s)) / 4 * (x ^ 2 * (1 + x ^ 2)) * E := by
          rw [hyx]; field_simp
      _ ≤ G ^ 3 * (B ^ 2 / s * 1) / 1 * (x ^ 2 * (1 + x ^ 2)) * E := by
          gcongr
          · rw [div_le_one hs]; exact hs1
          · norm_num
      _ = _ := by ring
  obtain ⟨p1, p2, p3, -, -, -⟩ := pow_facts x hx0
  have hR : 0 ≤ G ^ 3 * (B ^ 2 / s) := by positivity
  have hR1 : B ^ 2 / s ≤ G ^ 3 * (B ^ 2 / s) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG)
  have hsplit : z.im * cotHalf t - signMain V d K t =
      (z.im - (approx V d K t).im) * cotHalf t +
      ((approx V d K t).im * cotHalf t - exp (-(V * t ^ 2 / 2)) * th * cotHalf t) +
      (exp (-(V * t ^ 2 / 2)) * th * cotHalf t - signMain V d K t) := by ring
  have henv : envelope V t = (1 + x ^ 2) ^ 4 * E := by rw [envelope, hE, hu]
  rw [hsplit, henv]
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ 4 * (G ^ 3 * (B ^ 2 / s)) * (1 + x ^ 2) ^ 4 * E +
        2 * (G ^ 3 * (B ^ 2 / s)) * (1 + x ^ 2) ^ 4 * E +
        G ^ 3 * (B ^ 2 / s) * (1 + x ^ 2) ^ 4 * E := by
        refine add_le_add (add_le_add (c1.trans ?_) (c2.trans ?_)) (c3.trans ?_) <;> gcongr
    _ = _ := by ring

/-- The comparison of the atom kernel with the Gaussian near zero. -/
theorem near_atom (h : Scales V s B G d K) {z : ℂ} {t : ℝ}
    (hz : ‖z - approx V d K t‖ ≤ 2 * (B ^ 2 * V * t ^ 4) * exp (-(V * t ^ 2 / 4))) :
    |z.re - exp (-(V * t ^ 2 / 2))| ≤ 3 * (G ^ 3 * (B ^ 2 / V)) * envelope V t := by
  have hB := h.one_le_B
  have hG := h.one_le_G
  have hs := h.s_pos
  have hVpos : 0 < V := by rw [h.V_eq]; positivity
  set y := |t| with hydef
  set x := s * y with hx
  have hy : 0 ≤ y := abs_nonneg t
  have hx0 : 0 ≤ x := by positivity
  have ht2 : t ^ 2 = y ^ 2 := (sq_abs t).symm
  have ht4 : t ^ 4 = y ^ 4 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = _ := by rw [ht2]; ring
  have hu : V * t ^ 2 = x ^ 2 := by rw [ht2, h.V_eq, hx]; ring
  obtain ⟨e1, e2⟩ := exp_le_envelope_exp hVpos.le t
  set E := exp (-(V * t ^ 2 / 200)) with hE
  have hE0 : 0 < E := exp_pos _
  set th := d * t - K * t ^ 3 / 6 with hth
  have hthle : |th| ≤ G * B * y * (1 + x ^ 2) := by
    have := h.abs_phase_le t
    rwa [hu] at this
  have c1 : |z.re - (approx V d K t).re| ≤ 2 * (B ^ 2 / V) * x ^ 4 * E := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (hz.trans ?_)
    rw [ht4]
    calc _ ≤ 2 * (B ^ 2 * V * y ^ 4) * E := by gcongr
      _ = _ := by rw [h.V_eq, hx]; field_simp
  have c2 : |(approx V d K t).re - exp (-(V * t ^ 2 / 2))| ≤
      G ^ 2 * (B ^ 2 / V) * (x ^ 2 * (1 + x ^ 2) ^ 2) * E := by
    have h1 : (approx V d K t).re - exp (-(V * t ^ 2 / 2)) =
        exp (-(V * t ^ 2 / 2)) * (cos th - 1) := by rw [approx_re]; ring
    rw [h1, abs_mul, abs_of_pos (exp_pos _)]
    have h2 : |cos th - 1| ≤ (G * B * y * (1 + x ^ 2)) ^ 2 := by
      refine (abs_cos_sub_one_le th).trans ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hthle 2
    calc _ ≤ E * (G * B * y * (1 + x ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [h.V_eq, hx]; field_simp
  obtain ⟨-, -, -, -, p5, p6⟩ := pow_facts x hx0
  have hG2 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG (by norm_num)
  have hR1 : B ^ 2 / V ≤ G ^ 3 * (B ^ 2 / V) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG)
  have hsplit : z.re - exp (-(V * t ^ 2 / 2)) =
      (z.re - (approx V d K t).re) + ((approx V d K t).re - exp (-(V * t ^ 2 / 2))) := by ring
  have henv : envelope V t = (1 + x ^ 2) ^ 4 * E := by rw [envelope, hE, hu]
  rw [hsplit, henv]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * (G ^ 3 * (B ^ 2 / V)) * (1 + x ^ 2) ^ 4 * E +
        G ^ 3 * (B ^ 2 / V) * (1 + x ^ 2) ^ 4 * E := by
        refine add_le_add (c1.trans ?_) (c2.trans ?_) <;> gcongr
    _ = _ := by ring

/-- Away from zero, both the kernel and its main term are small. -/
theorem far_sign (h : Scales V s B G d K) {F e t : ℝ} (ht : 1 ≤ B * |t|)
    (hF : |F| ≤ 2 / |t| * exp (-(V * t ^ 2 / 200)) + e) :
    |F - signMain V d K t| ≤ 7 * (G ^ 3 * (B ^ 2 / s)) * envelope V t + e := by
  have hB := h.one_le_B
  have hG := h.one_le_G
  have hs := h.s_pos
  have hBs := h.B_le_s
  have hV : 0 ≤ V := by rw [h.V_eq]; positivity
  set y := |t| with hydef
  have hy : 0 < y := by
    by_contra hcon
    have : y = 0 := le_antisymm (not_lt.mp hcon) (abs_nonneg t)
    rw [this] at ht; norm_num at ht
  set x := s * y with hx
  have hx0 : 0 ≤ x := by positivity
  have ht2 : t ^ 2 = y ^ 2 := (sq_abs t).symm
  have hu : V * t ^ 2 = x ^ 2 := by rw [ht2, h.V_eq, hx]; ring
  obtain ⟨e1, e2⟩ := exp_le_envelope_exp hV t
  set E := exp (-(V * t ^ 2 / 200)) with hE
  have hE0 : 0 < E := exp_pos _
  have hBy : 1 ≤ (B * y) ^ 2 := one_le_pow₀ ht
  have hkey : B ≤ B ^ 2 / s * x ^ 2 := by
    calc B = B * 1 := by ring
      _ ≤ B * (B * y) ^ 2 := by gcongr
      _ = (B ^ 2 / s * x ^ 2) * (B / s) := by rw [hx]; field_simp
      _ ≤ (B ^ 2 / s * x ^ 2) * 1 := by
          gcongr
          rw [div_le_one hs]; exact hBs
      _ = _ := by ring
  have h1 : 2 / y ≤ 2 * (B ^ 2 / s * x ^ 2) := by
    have : 1 / y ≤ B := by rw [div_le_iff₀ hy]; exact ht
    calc 2 / y = 2 * (1 / y) := by ring
      _ ≤ 2 * (B ^ 2 / s * x ^ 2) := by linarith
  have h2 := h.abs_main_le t
  rw [hu] at h2
  obtain ⟨-, -, p3, p4, -, -⟩ := pow_facts x hx0
  have hG3 : G ≤ G ^ 3 := le_self_pow₀ hG (by norm_num)
  have hR1 : B ^ 2 / s ≤ G ^ 3 * (B ^ 2 / s) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG)
  have h3 : |signMain V d K t| ≤ 2 * (G ^ 3 * (B ^ 2 / s)) * (1 + x ^ 2) ^ 4 * E := by
    rw [hu] at e1
    calc _ ≤ 2 * (G * B * (1 + x ^ 2)) * exp (-(x ^ 2 / 2)) := h2
      _ ≤ 2 * (G ^ 3 * (B ^ 2 / s * x ^ 2) * (1 + x ^ 2)) * E := by gcongr
      _ = 2 * (G ^ 3 * (B ^ 2 / s)) * (x ^ 2 * (1 + x ^ 2)) * E := by ring
      _ ≤ _ := by gcongr
  have h4 : 2 / y * E ≤ 2 * (G ^ 3 * (B ^ 2 / s)) * (1 + x ^ 2) ^ 4 * E := by
    calc _ ≤ 2 * (B ^ 2 / s * x ^ 2) * E := by gcongr
      _ ≤ 2 * (G ^ 3 * (B ^ 2 / s) * (1 + x ^ 2) ^ 4) * E := by gcongr
      _ = _ := by ring
  have h5 : 0 ≤ G ^ 3 * (B ^ 2 / s) * (1 + x ^ 2) ^ 4 * E := by positivity
  rw [envelope, hu]
  have h6 : exp (-(x ^ 2 / 200)) = E := by rw [hE, hu]
  rw [h6]
  calc _ ≤ |F| + |signMain V d K t| := abs_sub _ _
    _ ≤ _ := by linarith

theorem far_atom (h : Scales V s B G d K) {F e t : ℝ} (ht : 1 ≤ B * |t|)
    (hF : |F| ≤ exp (-(V * t ^ 2 / 200)) + e) :
    |F - exp (-(V * t ^ 2 / 2))| ≤ 3 * (G ^ 3 * (B ^ 2 / V)) * envelope V t + e := by
  have hB := h.one_le_B
  have hG := h.one_le_G
  have hs := h.s_pos
  have hVpos : 0 < V := by rw [h.V_eq]; positivity
  set x := s * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  have hu : V * t ^ 2 = x ^ 2 := by rw [← sq_abs t, h.V_eq, hx]; ring
  obtain ⟨e1, e2⟩ := exp_le_envelope_exp hVpos.le t
  set E := exp (-(V * t ^ 2 / 200)) with hE
  have hE0 : 0 < E := exp_pos _
  have hBy : 1 ≤ (B * |t|) ^ 2 := one_le_pow₀ ht
  have hkey : 1 ≤ B ^ 2 / V * x ^ 2 := by
    calc 1 ≤ (B * |t|) ^ 2 := hBy
      _ = _ := by rw [h.V_eq, hx]; field_simp
  obtain ⟨-, -, -, p4, -, -⟩ := pow_facts x hx0
  have hR1 : B ^ 2 / V ≤ G ^ 3 * (B ^ 2 / V) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG)
  have h4 : E ≤ G ^ 3 * (B ^ 2 / V) * (1 + x ^ 2) ^ 4 * E := by
    refine le_mul_of_one_le_left hE0.le (hkey.trans ?_)
    gcongr
  have h5 : 0 ≤ G ^ 3 * (B ^ 2 / V) * (1 + x ^ 2) ^ 4 * E := by positivity
  have henv : envelope V t = (1 + x ^ 2) ^ 4 * E := by rw [envelope, hE, hu]
  rw [henv]
  calc _ ≤ |F| + |exp (-(V * t ^ 2 / 2))| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_pos (exp_pos _)]; linarith

end Scales

/-! ## Integration -/

theorem integral_signMain {V : ℝ} (hV : 0 < V) (d K : ℝ) :
    Integrable (signMain V d K) ∧
    ∫ t, signMain V d K t = 2 * √(2 * π / V) * (d - K / (6 * V)) := by
  have hb : 0 < V / 2 := by positivity
  have h1 := integrable_gauss hb
  have h2 := integrable_sq_gauss hb
  have heq : signMain V d K = fun t => 2 * d * exp (-(V / 2) * t ^ 2) -
      K / 3 * (t ^ 2 * exp (-(V / 2) * t ^ 2)) := by
    ext t
    rw [signMain, show -(V * t ^ 2 / 2) = -(V / 2) * t ^ 2 by ring]
    ring
  rw [heq]
  refine ⟨(h1.const_mul _).sub (h2.const_mul _), ?_⟩
  rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_gaussian, integral_sq_gauss hb, show π / (V / 2) = 2 * π / V by field_simp]
  field_simp
  ring

theorem envelope_bound : ∃ C : ℝ, 0 < C ∧ ∀ V t : ℝ, 0 ≤ V →
    envelope V t ≤ C * exp (-(V / 400) * t ^ 2) := by
  obtain ⟨C, hC, h⟩ := one_add_pow_mul_exp_le 4 (a := 1 / 400) (by norm_num)
  refine ⟨C, hC, fun V t hV => ?_⟩
  have h1 := h (V * t ^ 2) (by positivity)
  calc envelope V t ≤ C * exp (1 / 400 * (V * t ^ 2)) * exp (-(V * t ^ 2 / 200)) := by
        rw [envelope]; gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

/-- Integrating a pointwise comparison with a Gaussian envelope and a constant on `(-π, π]`. -/
theorem abs_integral_sub_le {F H : ℝ → ℝ} (hF : Integrable F) (hH : Integrable H) {a b e : ℝ}
    (hb : 0 < b)
    (h : ∀ t, t ≠ 0 → |F t - H t| ≤
      a * exp (-b * t ^ 2) + (Set.Ioc (-π) π).indicator (fun _ => e) t) :
    |(∫ t, F t) - ∫ t, H t| ≤ a * √(π / b) + 2 * π * e := by
  have hi1 : Integrable fun t : ℝ => a * exp (-b * t ^ 2) := (integrable_gauss hb).const_mul a
  have hi2 : Integrable ((Set.Ioc (-π) π).indicator fun _ : ℝ => e) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  rw [← integral_sub hF hH, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi1.add hi2) ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_ne_zero] with t ht using h t ht
  · have h3 := integral_add hi1 hi2
    simp only [Pi.add_apply]
    rw [h3, integral_const_mul, integral_gaussian, integral_indicator measurableSet_Ioc,
      setIntegral_const]
    simp only [measureReal_def, volume_Ioc, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]
    ring

/-- The normalising factor `1 / √(2 π V)`, the main term of `P(L = k)`. -/
def peak (V : ℝ) : ℝ := 1 / √(2 * π * V)

theorem peak_pos {V : ℝ} (hV : 0 < V) : 0 < peak V := by
  rw [peak]; have := pi_pos; positivity

theorem two_pi_mul_peak {V : ℝ} (hV : 0 < V) : 2 * π * peak V = √(2 * π / V) := by
  have hpi := pi_pos
  have h1 : √(2 * π / V) = √((2 * π) ^ 2 / (2 * π * V)) := by
    congr 1; field_simp
  rw [h1, sqrt_div (by positivity), sqrt_sq (by positivity), peak]
  ring

/-- The bound on the characteristic function away from zero that the expansion needs. -/
def TailBound (n : ℕ) (p : Fin m → ℝ) (l : Fin m → ℤ) (V B e : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ B * |t| → |t| ≤ π → ‖charSum p l t‖ ^ n ≤ exp (-(V * t ^ 2 / 200)) + e * |t|

/-- The uniform expansion of `P(L > k) - P(L < k)` and `P(L = k)`. The constant is absolute.
-/
theorem uniform_expansion : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (p : Fin m → ℝ) (l : Fin m → ℤ) (k : ℤ)
    (mu v c B G e : ℝ), StepLaw p l mu v c B → 1 ≤ n → 1 ≤ B → B ^ 2 ≤ n * v → 1 ≤ G →
    |n * mu - k| ≤ G * B → 0 ≤ e → TailBound n p l (n * v) B e →
    |mass n p {w | k < runSumInt l w} - mass n p {w | runSumInt l w < k} -
        2 * peak (n * v) * (n * mu - k - n * c / (6 * (n * v)))| ≤
      C * (G ^ 3 * (B ^ 2 / (n * v)) + e) ∧
    |mass n p {w | runSumInt l w = k} - peak (n * v)| ≤ C * (G ^ 3 * (B ^ 2 / (n * v)) + e) := by
  obtain ⟨C, hC, henv⟩ := envelope_bound
  have hpi := pi_pos
  refine ⟨7 * C * √(400 * π) + 4, by positivity, fun m n p l k mu v c B G e h hn hB hBV hG hd he
    htail => ?_⟩
  set V : ℝ := n * v with hVdef
  have hVpos : 0 < V := by nlinarith
  have hV1 : 1 ≤ V := le_trans (one_le_pow₀ hB) hBV
  set s := √V with hs
  have hspos : 0 < s := sqrt_pos.mpr hVpos
  have hss : V = s ^ 2 := (sq_sqrt hVpos.le).symm
  have hs1 : 1 ≤ s := by rw [hs]; exact one_le_sqrt.mpr hV1
  have hK : |(n : ℝ) * c| ≤ B * V := by
    rw [abs_mul, Nat.abs_cast, hVdef]
    have := mul_le_mul_of_nonneg_left h.abs_third_le (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hsc : Scales V s B G (n * mu - k) (n * c) :=
    ⟨hB, le_sqrt_of_sq_le hBV, hss, hG, hd, hK⟩
  set R := G ^ 3 * (B ^ 2 / s) with hR
  set R' := G ^ 3 * (B ^ 2 / V) with hR'
  have hR0 : 0 ≤ R := by positivity
  have hR0' : 0 ≤ R' := by positivity
  have hRR : R / s = R' := by rw [hR, hR', hss]; field_simp
  have hosc : ∀ t, ‖osc n p l k t‖ = ‖charSum p l t‖ ^ n := fun t => by
    rw [osc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
  have hnear : ∀ t, ¬ 1 ≤ B * |t| → ‖osc n p l k t - approx V (n * mu - k) (n * c) t‖ ≤
      2 * (B ^ 2 * V * t ^ 4) * exp (-(V * t ^ 2 / 4)) := fun t ht =>
    h.norm_osc_sub_approx_le hn k (not_le.mp ht).le
  have hsq : √(π / (V / 400)) = √(400 * π) / s := by
    rw [hs, ← sqrt_div (by positivity)]; congr 1; field_simp
  have hbpos : 0 < V / 400 := by positivity
  have hmemIoc : ∀ t : ℝ, t ∈ Set.Ioc (-π) π → |t| ≤ π := fun t ht =>
    abs_le.mpr ⟨ht.1.le, ht.2⟩
  have hsmall : ∀ t : ℝ, t ∉ Set.Ioc (-π) π → 1 ≤ B * |t| := by
    intro t ht
    have h1 : 1 ≤ |t| := by
      by_contra hcon
      have h2 := abs_lt.mp (not_le.mp hcon)
      exact ht ⟨by linarith [two_le_pi], by linarith [two_le_pi]⟩
    nlinarith
  constructor
  · obtain ⟨hF, hFi⟩ := sign_formula (n := n) p l k
    obtain ⟨hM, hMi⟩ := integral_signMain hVpos (n * mu - k) (n * c)
    have hpt : ∀ t, t ≠ 0 → |signKernel n p l k t - signMain V (n * mu - k) (n * c) t| ≤
        7 * R * C * exp (-(V / 400) * t ^ 2) + (Set.Ioc (-π) π).indicator (fun _ => 2 * e) t := by
      intro t ht
      have henv' : 7 * R * envelope V t ≤ 7 * R * C * exp (-(V / 400) * t ^ 2) := by
        rw [mul_assoc (7 * R)]
        exact mul_le_mul_of_nonneg_left (henv V t hVpos.le) (by positivity)
      have hytpos : 0 < |t| := abs_pos.mpr ht
      by_cases hmem : t ∈ Set.Ioc (-π) π
      · rw [signKernel, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        by_cases hBt : 1 ≤ B * |t|
        · refine (hsc.far_sign (e := 2 * e) hBt ?_).trans (by linarith)
          rw [abs_mul]
          have h1 : |(osc n p l k t).im| ≤ exp (-(V * t ^ 2 / 200)) + e * |t| :=
            ((Complex.abs_im_le_norm _).trans_eq (hosc t)).trans (htail t hBt (hmemIoc t hmem))
          calc _ ≤ (exp (-(V * t ^ 2 / 200)) + e * |t|) * (2 / |t|) := by
                gcongr
                exact abs_cotHalf_le ht (hmemIoc t hmem)
            _ = _ := by field_simp
        · have := hsc.near_sign ht (hmemIoc t hmem) (hnear t hBt)
          linarith
      · rw [signKernel, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        refine (hsc.far_sign (e := 0) (hsmall t hmem) ?_).trans (by linarith)
        rw [abs_zero]; positivity
    have h1 := abs_integral_sub_le hF hM hbpos hpt
    rw [hFi, hMi, hsq, ← two_pi_mul_peak hVpos] at h1
    have h2 : 2 * π * |mass n p {w | k < runSumInt l w} - mass n p {w | runSumInt l w < k} -
        2 * peak V * (n * mu - k - n * c / (6 * V))| ≤
        7 * R * C * (√(400 * π) / s) + 2 * π * (2 * e) := by
      rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π)]
      refine le_of_eq_of_le ?_ h1
      congr 1
      ring
    have h3 : 7 * R * C * (√(400 * π) / s) = 7 * C * √(400 * π) * R' := by rw [← hRR]; ring
    rw [h3] at h2
    have h4 : 7 * C * √(400 * π) * R' ≤ 2 * π * (7 * C * √(400 * π) * R') :=
      le_mul_of_one_le_left (by positivity) (by linarith [two_le_pi])
    have h5 := le_of_mul_le_mul_left (h2.trans (by linarith :
      _ ≤ 2 * π * (7 * C * √(400 * π) * R' + 2 * e))) (by positivity)
    refine h5.trans ?_
    have h6 : 0 ≤ 7 * C * √(400 * π) * e := by positivity
    nlinarith
  · obtain ⟨hF, hFi⟩ := atom_formula (n := n) p l k
    have hM : Integrable fun t : ℝ => exp (-(V * t ^ 2 / 2)) := by
      refine (integrable_gauss (b := V / 2) (by positivity)).congr (ae_of_all _ fun t => ?_)
      simp only; ring_nf
    have hMi : ∫ t : ℝ, exp (-(V * t ^ 2 / 2)) = √(2 * π / V) := by
      have h1 := integral_gaussian (V / 2)
      rw [show π / (V / 2) = 2 * π / V by field_simp] at h1
      rw [← h1]
      exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring_nf)
    have hpt : ∀ t, t ≠ 0 → |atomKernel n p l k t - exp (-(V * t ^ 2 / 2))| ≤
        3 * R' * C * exp (-(V / 400) * t ^ 2) + (Set.Ioc (-π) π).indicator (fun _ => 4 * e) t := by
      intro t ht
      have henv' : 3 * R' * envelope V t ≤ 3 * R' * C * exp (-(V / 400) * t ^ 2) := by
        rw [mul_assoc (3 * R')]
        exact mul_le_mul_of_nonneg_left (henv V t hVpos.le) (by positivity)
      by_cases hmem : t ∈ Set.Ioc (-π) π
      · rw [atomKernel, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        by_cases hBt : 1 ≤ B * |t|
        · refine (hsc.far_atom (e := 4 * e) hBt ?_).trans (by linarith)
          have h1 : |(osc n p l k t).re| ≤ exp (-(V * t ^ 2 / 200)) + e * |t| :=
            ((Complex.abs_re_le_norm _).trans_eq (hosc t)).trans (htail t hBt (hmemIoc t hmem))
          have h2 : e * |t| ≤ e * 4 :=
            mul_le_mul_of_nonneg_left ((hmemIoc t hmem).trans pi_le_four) he
          linarith
        · have := hsc.near_atom (hnear t hBt)
          linarith
      · rw [atomKernel, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        refine (hsc.far_atom (e := 0) (hsmall t hmem) ?_).trans (by linarith)
        rw [abs_zero]; positivity
    have h1 := abs_integral_sub_le hF hM hbpos hpt
    rw [hFi, hMi, hsq, ← two_pi_mul_peak hVpos] at h1
    have h2 : 2 * π * |mass n p {w | runSumInt l w = k} - peak V| ≤
        3 * R' * C * (√(400 * π) / s) + 2 * π * (4 * e) := by
      rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π)]
      refine le_of_eq_of_le ?_ h1
      congr 1
      ring
    have h3 : 3 * R' * C * (√(400 * π) / s) ≤ 7 * C * √(400 * π) * R' := by
      calc _ ≤ 3 * R' * C * (√(400 * π) / 1) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ C * √(400 * π) * R' := by positivity
          linarith
    have h4 : 7 * C * √(400 * π) * R' ≤ 2 * π * (7 * C * √(400 * π) * R') :=
      le_mul_of_one_le_left (by positivity) (by linarith [two_le_pi])
    have h5 := le_of_mul_le_mul_left (h2.trans (by linarith :
      _ ≤ 2 * π * (7 * C * √(400 * π) * R' + 4 * e))) (by positivity)
    refine h5.trans ?_
    have h6 : 0 ≤ 7 * C * √(400 * π) * e := by positivity
    nlinarith

end HorizonLawUndefeatedHorseRaceBets
