/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Edgeworth

/-!
# The number of wins of one horse

The uniform binomial expansion (Lemma 4 of the written proof), with an error of order `1 / V` for a
variance `V ≥ 1` and integers within `3` of the mean, and its consequence for medians: once the
variance is large, every median of the number of wins is within `3` of the mean.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {m n : ℕ}

/-- The indicator of the horse `j`. Its sum over the races is the number of wins of `j`. -/
def ind (j : Fin m) (i : Fin m) : ℤ := if i = j then 1 else 0

theorem stepLaw_ind {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (j : Fin m) :
    StepLaw p (ind j) (p j) (p j * (1 - p j)) (p j * (1 - p j) * (1 - 2 * p j)) 1 := by
  have hj1 : p j ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  have hsplit : ∀ f : ℤ → ℝ, ∑ i, p i * f (ind j i) = p j * f 1 + (1 - p j) * f 0 := by
    intro f
    have h2 : ∑ i ∈ Finset.univ.erase j, p i = 1 - p j := by
      rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← h2, Finset.sum_mul]
    congr 1
    · simp [ind]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [ind, Finset.ne_of_mem_erase hi]
  refine ⟨hp, h1, ?_, ?_, ?_, fun i => ?_⟩
  · have := hsplit fun z => (z : ℝ)
    simpa using this
  · have := hsplit fun z => ((z : ℝ) - p j) ^ 2
    rw [this]; push_cast; ring
  · have := hsplit fun z => ((z : ℝ) - p j) ^ 3
    rw [this]; push_cast; ring
  · have h0 := hp j
    rw [abs_le]
    by_cases h : i = j <;> simp [ind, h] <;> constructor <;> linarith

theorem charSum_ind {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) (j : Fin m) (t : ℝ) :
    charSum p (ind j) t = ((1 - p j : ℝ) : ℂ) + (p j : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have h2 : ∑ i ∈ Finset.univ.erase j, p i = 1 - p j := by
    rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
  rw [charSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← h2, add_comm]
  congr 1
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [ind, Finset.ne_of_mem_erase hi]
  · simp [ind]

/-- A Gaussian bound from a bound on the square of the modulus. -/
theorem norm_le_exp_of_sq {z : ℂ} {a : ℝ} (h : ‖z‖ ^ 2 ≤ 1 - 2 * a) : ‖z‖ ≤ exp (-a) := by
  have h2 : ‖z‖ ^ 2 ≤ exp (-a) ^ 2 := by
    rw [← exp_nat_mul]
    refine h.trans ?_
    have := add_one_le_exp (((2 : ℕ) : ℝ) * -a)
    push_cast at this ⊢
    linarith
  exact le_of_sq_le_sq h2 (exp_pos _).le

theorem normSq_two_point (a b t : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 =
      (a + b) ^ 2 - 2 * (a * b * (1 - cos t)) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination b ^ 2 * sin_sq_add_cos_sq t

/-- `1 - cos t` against `t ^ 2`, with a rational constant. -/
theorem one_sub_cos_ge {t : ℝ} (ht : |t| ≤ π) : t ^ 2 / 8 ≤ 1 - cos t := by
  have h1 := cos_le_one_sub_mul_cos_sq ht
  have h2 : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := pi_le_four
    have := pi_pos
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  linarith

theorem tailBound_ind {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (j : Fin m) :
    TailBound n p (ind j) (n * (p j * (1 - p j))) 1 0 := by
  intro t _ ht
  have hv := (stepLaw_ind hp h1 j).var_nonneg
  set v := p j * (1 - p j) with hvdef
  have h2 : ‖charSum p (ind j) t‖ ≤ exp (-(v * (t ^ 2 / 8))) := by
    refine norm_le_exp_of_sq ?_
    rw [charSum_ind h1, normSq_two_point]
    have := mul_le_mul_of_nonneg_left (one_sub_cos_ge ht) hv
    have h3 : (1 - p j) * p j * (1 - cos t) = v * (1 - cos t) := by rw [hvdef]; ring
    rw [h3]
    linarith
  calc _ ≤ exp (-(v * (t ^ 2 / 8))) ^ n := pow_le_pow_left₀ (norm_nonneg _) h2 n
    _ = exp (-(n * v * t ^ 2 / 8)) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (-(n * v * t ^ 2 / 200)) := by
        have : 0 ≤ (n : ℝ) * v * t ^ 2 := by positivity
        exact exp_le_exp.mpr (by linarith)
    _ = _ := by ring

/-- The phase centre `T = n q - (1 - 2 q) / 6` of the binomial expansion. -/
def centre (n : ℕ) (q : ℝ) : ℝ := n * q - (1 - 2 * q) / 6

/-- Lemma 4 of the written proof, for the number of wins of the horse `j`. -/
theorem binomial_expansion : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (p : Fin m → ℝ) (j : Fin m) (k : ℤ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → 1 ≤ n * (p j * (1 - p j)) → |n * p j - k| ≤ 3 →
    |mass n p {w | runSumInt (ind j) w ≤ k} -
        (1 / 2 + peak (n * (p j * (1 - p j))) * (k - centre n (p j) + 1 / 2))| ≤
      C / (n * (p j * (1 - p j))) ∧
    |mass n p {w | k ≤ runSumInt (ind j) w} -
        (1 / 2 + peak (n * (p j * (1 - p j))) * (centre n (p j) - k + 1 / 2))| ≤
      C / (n * (p j * (1 - p j))) := by
  obtain ⟨C, hC, h⟩ := uniform_expansion
  refine ⟨27 * C, by positivity, fun m n p j k hp h1 hV hk => ?_⟩
  have hv0 := (stepLaw_ind hp h1 j).var_nonneg
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at hV
    · exact hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hvpos : 0 < p j * (1 - p j) := by
    rcases hv0.eq_or_lt with h0 | h0
    · rw [← h0] at hV; norm_num at hV
    · exact h0
  obtain ⟨e1, e2⟩ := h m n p (ind j) k _ _ _ 1 3 0 (stepLaw_ind hp h1 j) hn le_rfl
    (by simpa using hV) (by norm_num) (by simpa using hk) le_rfl (tailBound_ind hp h1 j)
  have htri := mass_trichotomy (n := n) h1 (ind j) k
  have hle : mass n p {w | runSumInt (ind j) w ≤ k} = mass n p {w | runSumInt (ind j) w < k} +
      mass n p {w | runSumInt (ind j) w = k} := by
    rw [← mass_union]
    · congr 1; ext w; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
    · rw [Set.disjoint_left]; intro w hw hw'; simp only [Set.mem_ofPred_eq] at hw hw'; omega
  have hge : mass n p {w | k ≤ runSumInt (ind j) w} = mass n p {w | k < runSumInt (ind j) w} +
      mass n p {w | runSumInt (ind j) w = k} := by
    rw [← mass_union]
    · congr 1; ext w; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
    · rw [Set.disjoint_left]; intro w hw hw'; simp only [Set.mem_ofPred_eq] at hw hw'; omega
  have hcum : (n : ℝ) * (p j * (1 - p j) * (1 - 2 * p j)) / (6 * (n * (p j * (1 - p j)))) =
      (1 - 2 * p j) / 6 := by
    have hv' := hvpos.ne'
    have hn' : (n : ℝ) ≠ 0 := by linarith
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [hcum] at e1
  set V := (n : ℝ) * (p j * (1 - p j)) with hVdef
  have herr : C * (3 ^ 3 * (1 ^ 2 / V) + 0) = 27 * C / V := by ring
  rw [herr] at e1 e2
  rw [abs_le] at e1 e2
  rw [hle, hge, centre]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The error of the expansions is small against the peak once the variance is large. -/
theorem exists_div_le_peak {C e : ℝ} (hC : 0 < C) (he : 0 < e) :
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → C / V ≤ e * peak V := by
  refine ⟨max 1 (2 * π * (C / e) ^ 2), le_max_left _ _, fun V hV => ?_⟩
  have h1 : 1 ≤ V := (le_max_left _ _).trans hV
  have h2 : 2 * π * (C / e) ^ 2 ≤ V := (le_max_right _ _).trans hV
  have hVpos : 0 < V := by linarith
  have hpi := pi_pos
  have h3 : √(2 * π * V) ≤ e * V / C := by
    refine (sqrt_le_left (by positivity)).mpr ?_
    calc 2 * π * V = 2 * π * (C / e) ^ 2 * (V * (e / C) ^ 2) := by field_simp
      _ ≤ V * (V * (e / C) ^ 2) := by gcongr
      _ = _ := by ring
  rw [peak, mul_one_div, div_le_div_iff₀ hVpos (by positivity)]
  rw [le_div_iff₀ hC] at h3
  linarith

/-- For a large variance, a median of the number of wins is within `3` of the mean. -/
theorem median_near_mean : ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ (m n : ℕ) (p : Fin m → ℝ) (j : Fin m) (y : ℝ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → V₀ ≤ n * (p j * (1 - p j)) →
    mass n p {w | y < (runSumInt (ind j) w : ℝ)} ≤ 1 / 2 →
    mass n p {w | (runSumInt (ind j) w : ℝ) < y} ≤ 1 / 2 → |n * p j - y| ≤ 3 := by
  obtain ⟨C, hC, h⟩ := binomial_expansion
  obtain ⟨V₀, hV₀, hpk⟩ := exists_div_le_peak hC (e := 1 / 2) (by norm_num)
  refine ⟨V₀, hV₀, fun m n p j y hp h1 hV hy1 hy2 => ?_⟩
  have hj0 := hp j
  have hj1 : p j ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  have hpk' := hpk _ hV
  have hVpos : 0 < (n : ℝ) * (p j * (1 - p j)) := by linarith
  have hppos := peak_pos hVpos
  by_contra hcon
  rw [abs_le, not_and_or, not_le, not_le] at hcon
  rcases hcon with hcon | hcon
  · -- the median is too large
    set k : ℤ := ⌊(n : ℝ) * p j⌋ + 2 with hk
    have hf1 := Int.floor_le ((n : ℝ) * p j)
    have hf2 := Int.lt_floor_add_one ((n : ℝ) * p j)
    have hkR : (k : ℝ) = (⌊(n : ℝ) * p j⌋ : ℝ) + 2 := by rw [hk]; push_cast; ring
    obtain ⟨e1, -⟩ := h m n p j k hp h1 (hV₀.trans hV) (by rw [abs_le]; constructor <;> linarith)
    have h2 := mass_add_compl (n := n) h1 {w | runSumInt (ind j) w ≤ k}
    have h3 := mass_add_compl (n := n) h1 {w | (runSumInt (ind j) w : ℝ) < y}
    have h4 : mass n p {w | (runSumInt (ind j) w : ℝ) < y}ᶜ ≤
        mass n p {w | runSumInt (ind j) w ≤ k}ᶜ := by
      refine mass_mono hp fun w hw => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, not_le] at hw ⊢
      have : (k : ℝ) < runSumInt (ind j) w := by linarith
      exact_mod_cast this
    have h5 : 1 ≤ (k : ℝ) - centre n (p j) + 1 / 2 := by rw [centre]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hppos.le
    have h7 := (abs_le.mp e1).1
    linarith
  · -- the median is too small
    set k : ℤ := ⌈(n : ℝ) * p j⌉ - 2 with hk
    have hf1 := Int.le_ceil ((n : ℝ) * p j)
    have hf2 := Int.ceil_lt_add_one ((n : ℝ) * p j)
    have hkR : (k : ℝ) = (⌈(n : ℝ) * p j⌉ : ℝ) - 2 := by rw [hk]; push_cast; ring
    obtain ⟨-, e1⟩ := h m n p j k hp h1 (hV₀.trans hV) (by rw [abs_le]; constructor <;> linarith)
    have h2 := mass_add_compl (n := n) h1 {w | k ≤ runSumInt (ind j) w}
    have h3 := mass_add_compl (n := n) h1 {w | y < (runSumInt (ind j) w : ℝ)}
    have h4 : mass n p {w | y < (runSumInt (ind j) w : ℝ)}ᶜ ≤
        mass n p {w | k ≤ runSumInt (ind j) w}ᶜ := by
      refine mass_mono hp fun w hw => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, not_le] at hw ⊢
      have : (runSumInt (ind j) w : ℝ) < k := by linarith
      exact_mod_cast this
    have h5 : 1 ≤ centre n (p j) - (k : ℝ) + 1 / 2 := by rw [centre]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hppos.le
    have h7 := (abs_le.mp e1).1
    linarith

end HorizonLawUndefeatedHorseRaceBets
