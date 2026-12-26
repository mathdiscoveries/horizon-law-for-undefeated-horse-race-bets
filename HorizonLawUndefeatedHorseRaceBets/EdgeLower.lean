/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.EdgeTools

/-!
# The lower bound at an edge of the simplex

In a race with positive win probabilities that add up to `1` and positive odds, let two different
horses `u` and `v` have the probabilities `(1 - r) q` and `(1 - r) (1 - q)`, where `0 < q < 1` is
fixed. For every `e > 0` and all sufficiently small `r > 0`, depending on `q` and `e`, some horizon
`n` with an undefeated bet on `u` and `v` alone has
`r ^ 2 n ^ 3 ≥ 4 d(q) ^ 2 / (2 π q (1 - q)) - e`.
The bounded return gaps of the rotation by `q` supply a horizon with a good phase.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

/-- The lower bound at an edge. -/
theorem edge_lower {q e : ℝ} (h0 : 0 < q) (h1 : q < 1) (he : 0 < e) : ∃ s : ℝ, 0 < s ∧
    ∀ (m : ℕ) (p o : Fin m → ℝ) (u v : Fin m) (r : ℝ), u ≠ v → (∀ i, 0 < p i) →
    ∑ i, p i = 1 → (∀ i, 0 < o i) → p u = (1 - r) * q → p v = (1 - r) * (1 - q) → 0 < r → r < s →
    ∃ n ∈ pairHorizons p o u v,
      4 * edgeDepth q ^ 2 / (2 * π * (q * (1 - q))) - e ≤ r ^ 2 * (n : ℝ) ^ 3 := by
  obtain ⟨C, hC, hsuf⟩ := pair_sufficient
  have hpi := pi_pos
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = q * (1 - q) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hd3 := third_le_edgeDepth h0 h1
  have hdh := edgeDepth_le_half q
  obtain ⟨t, ht, -, htd⟩ := edgeDepth_attained q
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = edgeDepth q := ⟨_, rfl⟩
  rw [← hd] at hd3 hdh htd ⊢
  rw [← hw]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min (1 / 12) (e * (2 * π * w) / 32) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact lt_min (by norm_num) (by positivity)
  have hy1 : y ≤ 1 / 12 := by rw [hy]; exact min_le_left _ _
  have hy2 : y ≤ e * (2 * π * w) / 32 := by rw [hy]; exact min_le_right _ _
  obtain ⟨V₀, hV₀, hpk⟩ := exists_div_le_peak hC hy0
  obtain ⟨G, hG⟩ := exists_return_gap ht hy0
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (d - 2 * y) * (1 - y) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact mul_pos (by linarith) (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * a ^ 2 / (2 * π * w) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hZK : 4 * d ^ 2 / (2 * π * w) - e / 2 ≤ Z := by
    have b1 : d - 3 * y ≤ a := by rw [ha]; nlinarith
    have b2 := pow_le_pow_left₀ (by linarith) b1 2
    have b3 : 4 * d ^ 2 - 16 * y ≤ 4 * a ^ 2 := by nlinarith
    have hK : 4 * d ^ 2 / (2 * π * w) - e / 2 =
        (4 * d ^ 2 - e * (2 * π * w) / 2) / (2 * π * w) := by field_simp
    rw [hK, hZ]
    gcongr
    linarith
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : ℝ,
    Y₀ = (G + 1 + V₀ / w) + Z / y ^ 2 + 6 * (G + 1) * Z / e := ⟨_, rfl⟩
  have k1 : 0 < V₀ / w := div_pos (by linarith) hw0
  have k2 : 0 < Z / y ^ 2 := by positivity
  have k3 : 0 < 6 * (G + 1) * Z / e := by positivity
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hY₀0 : 0 < Y₀ := by linarith
  refine ⟨min 1 (Z / Y₀ ^ 3), by positivity, fun m p o u v r huv hp hsum ho hu hv hr0 hrs => ?_⟩
  have r1 : r < 1 := hrs.trans_le (min_le_left _ _)
  have r2 : r < Z / Y₀ ^ 3 := hrs.trans_le (min_le_right _ _)
  -- the target size
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 < Y ∧ Y ^ 3 * r ^ 2 = Z := by
    refine ⟨(Z / r ^ 2) ^ (1 / 3 : ℝ), by positivity, ?_⟩
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    norm_num
    field_simp
  have hYY : Y₀ ≤ Y := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hY0.le ?_
    rw [lt_div_iff₀ (by positivity)] at r2
    have : r ^ 2 * Y₀ ^ 3 ≤ r * Y₀ ^ 3 := by gcongr; nlinarith
    have h2 : Y₀ ^ 3 * r ^ 2 ≤ Y ^ 3 * r ^ 2 := by rw [hY]; linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hfl := Nat.floor_le hY0.le
  have hfl2 := Nat.lt_floor_add_one Y
  have hGY : G ≤ ⌊Y⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨n, n1, n2, n3⟩ := hG (⌊Y⌋₊ - G)
  have n4 : (n : ℝ) ≤ Y := by
    have : n ≤ ⌊Y⌋₊ := by omega
    have : (n : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast this
    linarith
  have n5 : Y - (G + 1) ≤ n := by
    have : ⌊Y⌋₊ ≤ n + G := by omega
    have : (⌊Y⌋₊ : ℝ) ≤ n + G := by exact_mod_cast this
    linarith
  refine ⟨n, ?_, ?_⟩
  · have hnV : V₀ ≤ n * w := by
      have : V₀ / w ≤ n := by linarith
      rwa [div_le_iff₀ hw0] at this
    have hVpos : 0 < n * w := by linarith
    have hppos := peak_pos hVpos
    have hdiv := hpk _ hnV
    have hround : |((round (centre n q) : ℤ) : ℝ) - centre n q| ≤ 1 / 2 - d + y := by
      rw [abs_sub_comm, ← UnitAddCircle.norm_eq, centre_class]
      have e1 : (((n : ℝ) * q : ℝ) : UnitAddCircle) - phase q =
          ((((n : ℝ) * q : ℝ) : UnitAddCircle) - t) + (t - phase q) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    set k := round (centre n q) with hk
    have hnr0 : 0 ≤ (n : ℝ) * r := by positivity
    have hnry : n * r ≤ y := by
      refine le_of_sq_le_sq ?_ hy0.le
      have b1 : (n * r) ^ 2 ≤ (Y * r) ^ 2 := by gcongr
      have b2 : (Y * r) ^ 2 * Y = Z := by rw [← hY]; ring
      have b3 : Z / y ^ 2 ≤ Y := by linarith
      rw [div_le_iff₀ (by positivity)] at b3
      have b4 : (Y * r) ^ 2 * Y ≤ y ^ 2 * Y := by linarith
      exact b1.trans (le_of_mul_le_mul_right b4 hY0)
    have hmain : n * r / 2 ≤ a * peak (n * w) := by
      rw [half_le_peak_iff hr0.le ha0.le hVpos]
      calc 2 * π * w * (r ^ 2 * (n : ℝ) ^ 3) ≤ 2 * π * w * (r ^ 2 * Y ^ 3) := by gcongr
        _ = 2 * π * w * Z := by rw [← hY]; ring
        _ = _ := by rw [hZ]; field_simp
    have hbound : (d - 2 * y) * peak (n * w) ≤
        peak (n * w) * (1 / 2 - |(k : ℝ) - centre n q|) - C / (n * w) := by
      have := mul_le_mul_of_nonneg_left (by linarith : d - y ≤ 1 / 2 - |(k : ℝ) - centre n q|)
        hppos.le
      linarith
    have hb0 : 0 ≤ (d - 2 * y) * peak (n * w) := mul_nonneg (by linarith) hppos.le
    refine hsuf m n p o u v r q k (fun i => (hp i).le) hsum ho huv hr0.le r1.le h0.le h1.le hu hv
      (by rw [← hw]; linarith) ?_ (by rw [← hw]; linarith) ?_
    · have e1 : (n : ℝ) * q - k = (centre n q - k) + (1 - 2 * q) / 6 := by rw [centre]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have e2 : |(1 - 2 * q) / 6| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [abs_sub_comm] at hround
      linarith
    · rw [← hw]
      set b := peak (n * w) * (1 / 2 - |(k : ℝ) - centre n q|) - C / (n * w)
      have c1 : a * peak (n * w) = (d - 2 * y) * peak (n * w) * (1 - y) := by rw [ha]; ring
      have c2 : (d - 2 * y) * peak (n * w) * (1 - y) ≤ b * (1 - n * r) :=
        mul_le_mul hbound (by linarith) (by linarith) (by linarith)
      linarith
  · have hle : 0 ≤ Y - (G + 1) := by linarith
    have c1 := pow_le_pow_left₀ hle n5 3
    have c2 : Y ^ 3 - 3 * (G + 1) * Y ^ 2 ≤ (Y - (G + 1)) ^ 3 := by
      have : 0 ≤ ((G : ℝ) + 1) ^ 2 * (3 * Y - (G + 1)) := by
        apply mul_nonneg (by positivity); linarith
      linarith
    have c3 : r ^ 2 * (3 * (G + 1) * Y ^ 2) ≤ e / 2 := by
      have b3 : 6 * (G + 1) * Z / e ≤ Y := by linarith
      rw [div_le_iff₀ he] at b3
      have b4 : r ^ 2 * (3 * (G + 1) * Y ^ 2) * Y = 3 * (G + 1) * Z := by rw [← hY]; ring
      have b5 : r ^ 2 * (3 * (G + 1) * Y ^ 2) * Y ≤ e / 2 * Y := by linarith
      exact le_of_mul_le_mul_right b5 hY0
    have c4 := mul_le_mul_of_nonneg_left (c2.trans c1) (sq_nonneg r)
    linarith

end HorizonLawUndefeatedHorseRaceBets
