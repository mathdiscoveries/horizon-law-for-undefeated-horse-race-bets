/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.EdgeTools

/-!
# The upper bound at an edge of the simplex

In a race with positive win probabilities that add up to `1` and positive odds, let two different
horses `u` and `v` have the probabilities `(1 - r) q` and `(1 - r) (1 - q)`, where `0 < q < 1` is
fixed. For every `e > 0` and all sufficiently small `r > 0`, depending on `q` and `e`, every
horizon `n` with an undefeated bet has `r ^ 2 n ^ 3 ≤ 4 d(q) ^ 2 / (2 π q (1 - q)) + e`. The
distance of the phase of the binomial median from the integers enters here.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

/-- The upper bound at an edge. -/
theorem edge_upper {q e : ℝ} (h0 : 0 < q) (h1 : q < 1) (he : 0 < e) : ∃ s : ℝ, 0 < s ∧
    ∀ (m : ℕ) (p o : Fin m → ℝ) (u v : Fin m) (r : ℝ) (n : ℕ), u ≠ v → (∀ i, 0 < p i) →
    ∑ i, p i = 1 → (∀ i, 0 < o i) → p u = (1 - r) * q → p v = (1 - r) * (1 - q) → 0 < r → r < s →
    n ∈ horizons p o →
    r ^ 2 * (n : ℝ) ^ 3 ≤ 4 * edgeDepth q ^ 2 / (2 * π * (q * (1 - q))) + e := by
  obtain ⟨C₀, hC₀, hb⟩ := group_bound
  obtain ⟨C, V₀, hC, hV₀, hnec⟩ := pair_necessary
  have hpi := pi_pos
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = q * (1 - q) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hd3 := third_le_edgeDepth h0 h1
  have hdh := edgeDepth_le_half q
  have hdge := fun (n : ℕ) (hn : 1 ≤ n) => edgeDepth_ge (nsmul_mem_orbitClosure hn q)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = edgeDepth q := ⟨_, rfl⟩
  rw [← hd] at hd3 hdh hdge ⊢
  rw [← hw]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min 1 (e * (2 * π * w) / 8) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := by rw [hy]; exact min_le_left _ _
  have hy2 : y ≤ e * (2 * π * w) / 8 := by rw [hy]; exact min_le_right _ _
  obtain ⟨V₁, hV₁, hpk⟩ := exists_div_le_peak hC hy0
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = min q (1 - q) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; have := lt_min h0 h1q; linarith
  have hg1 : 2 * g ≤ q := by rw [hg]; linarith [min_le_left q (1 - q)]
  have hg2 : 2 * g ≤ 1 - q := by rw [hg]; linarith [min_le_right q (1 - q)]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max V₀ V₁ / w := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]; have := le_max_left V₀ V₁; exact div_pos (by linarith) hw0
  refine ⟨min (min g (g / (16 * C₀))) (e / X ^ 3), by positivity,
    fun m p o u v r n huv hp hsum ho hu hv hr0 hrs hn => ?_⟩
  have r1 : r < g := hrs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : r < g / (16 * C₀) := hrs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : r < e / X ^ 3 := hrs.trans_le (min_le_right _ _)
  obtain ⟨hn1, b, hbet, hund⟩ := hn
  have hx := (undefeated_iff_isMedianPoint (fun i => (hp i).le) ho hbet).mp hund
  have hx0 : ∀ i, 0 ≤ (n : ℝ) * b i := fun i => mul_nonneg (Nat.cast_nonneg n) (hbet.1 i)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have p1 : g ≤ p u := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - r) h0.le
    linarith
  have p2 : g ≤ p v := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - r) h1q.le
    linarith
  have p3 : p u + p v = 1 - r := by rw [hu, hv]; ring
  have p4 : p u ≤ q := by rw [hu]; exact mul_le_of_le_one_left h0.le (by linarith)
  have p5 : p v ≤ 1 - q := by rw [hv]; exact mul_le_of_le_one_left h1q.le (by linarith)
  have hcube : (n : ℝ) ^ 3 * (g * r ^ 2) ≤ C₀ := by
    have a := hb m n p (fun i => (n : ℝ) * b i) {u} {v} g r hg0.le hr0 (by simpa using huv)
    simp only [Finset.sum_singleton] at a
    exact a (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hsum hn1 hx0 hx
  have hnr : n * r < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [lt_div_iff₀ (by positivity)] at r2
    have t1 := mul_le_mul_of_nonneg_right hcube hr0.le
    have t2 : g * (n * r : ℝ) ^ 3 = (n : ℝ) ^ 3 * (g * r ^ 2) * r := by ring
    have t3 : g * (n * r : ℝ) ^ 3 < g * (1 / 2) ^ 3 := by rw [t2]; linarith
    exact lt_of_mul_lt_mul_left t3 hg0.le
  have hK0 : 0 ≤ 4 * d ^ 2 / (2 * π * w) := by positivity
  rcases lt_or_ge (n * w) (max V₀ V₁) with hV | hV
  · have hnX : (n : ℝ) ≤ X := by rw [hX, le_div_iff₀ hw0]; exact hV.le
    have t1 : r ^ 2 * (n : ℝ) ^ 3 ≤ r * X ^ 3 := by
      have : r ^ 2 ≤ r := by nlinarith
      gcongr
    rw [lt_div_iff₀ (by positivity)] at r3
    linarith
  · obtain ⟨k, hk⟩ := hnec m n p (fun i => (n : ℝ) * b i) u v r q (fun i => (hp i).le) hsum hx0
      hx huv hr0.le (by linarith) h0.le h1.le hu hv
      (by rw [← hw]; exact (le_max_left _ _).trans hV) hnr
    rw [← hw] at hk
    have hdiv := hpk _ ((le_max_right _ _).trans hV)
    have hVpos : 0 < n * w := by positivity
    have hppos := peak_pos hVpos
    have hdep : 1 / 2 - |(k : ℝ) - centre n q| ≤ d := by
      have a1 := hdge n hn1
      rw [← centre_class] at a1
      have a2 := norm_coe_le_abs_sub (centre n q) k
      rw [abs_sub_comm] at a2
      linarith
    have a3 := mul_le_mul_of_nonneg_left hdep hppos.le
    have a4 : n * r / 2 ≤ (d + y) * peak (n * w) := by linarith
    have a6 := (half_le_peak_iff hr0.le (by linarith) hVpos).mp a4
    have a7 : 4 * (d + y) ^ 2 ≤ 4 * d ^ 2 + 8 * y := by
      have := mul_le_mul_of_nonneg_left (by linarith : 2 * d + y ≤ 2) hy0.le
      linarith
    have hK : 4 * d ^ 2 / (2 * π * w) + e = (4 * d ^ 2 + e * (2 * π * w)) / (2 * π * w) := by
      field_simp
    rw [hK, le_div_iff₀ (by positivity)]
    linarith

end HorizonLawUndefeatedHorseRaceBets
