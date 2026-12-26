/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.PairCriterion
public import HorizonLawUndefeatedHorseRaceBets.UpperBound

/-!
# The uniform lower bound for the last horizon

Let `p` be in decreasing order. If `p_2` is at most a fixed multiple of `1 - p_1 - p_2`, the bound
uses the bet on the favourite alone at the horizon `⌊1 / (2 (1 - p_1))⌋` when this number is
positive, and `1 + N(p) ≥ 1` when it is `0`. Otherwise a bet on the two most likely horses is
undefeated at one of two horizons chosen by the phase of the binomial median (Section 6 of the
written proof).
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

/-- The bet on the favourite alone. -/
theorem favourite_horizon {m : ℕ} {p o : Fin m → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (ho : ∀ i, 0 < o i) (hb : BddAbove (horizons p o)) (u : Fin m) (hu : 0 < 1 - p u) :
    1 / (2 * (1 - p u)) ≤ 1 + (lastHorizon p o : ℝ) := by
  set e := 1 - p u with he
  have hfl := Nat.lt_floor_add_one (1 / (2 * e))
  have hfl2 := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * e))
  set n := ⌊1 / (2 * e)⌋₊ with hn
  suffices h : n ≤ lastHorizon p o by
    have : (n : ℝ) ≤ lastHorizon p o := by exact_mod_cast h
    linarith
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  refine le_csSup hb (mem_horizons_of_single (fun i => (hp i).le) h1 ho h0 u ?_)
  have h2 := one_sub_mul_le_pow (r := e) (by linarith [hp u]) n
  have h3 : (n : ℝ) * e ≤ 1 / 2 := by
    calc (n : ℝ) * e ≤ 1 / (2 * e) * e := by gcongr
      _ = 1 / 2 := by field_simp
  have h4 : 1 - e = p u := by rw [he]; ring
  rw [h4] at h2
  linarith

/-- One of two horizons has a good phase. -/
theorem exists_good_phase {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) (a : ℕ) : ∃ n : ℕ, a ≤ n ∧
    (n : ℝ) ≤ a + 1 + 1 / (4 * q) ∧ ∃ k : ℤ, |(k : ℝ) - centre n q| ≤ 3 / 8 := by
  by_cases h : |centre a q - round (centre a q)| ≤ 3 / 8
  · refine ⟨a, le_rfl, by have : 0 < 1 / (4 * q) := by positivity
                          linarith, round (centre a q), ?_⟩
    rw [abs_sub_comm]; exact h
  · set s := ⌈1 / (4 * q)⌉₊ with hs
    have s1 := Nat.le_ceil (1 / (4 * q))
    have s2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (4 * q))
    have t1 : 1 / 4 ≤ s * q := by
      calc (1 : ℝ) / 4 = 1 / (4 * q) * q := by field_simp
        _ ≤ _ := by gcongr
    have t2 : s * q ≤ 3 / 4 := by
      calc (s : ℝ) * q ≤ (1 / (4 * q) + 1) * q := by gcongr
        _ = 1 / 4 + q := by field_simp
        _ ≤ _ := by linarith
    have hc : centre (a + s) q = centre a q + s * q := by
      rw [centre, centre]; push_cast; ring
    have hr := abs_sub_round (centre a q)
    have hr' := abs_le.mp hr
    refine ⟨a + s, Nat.le_add_right a s, by push_cast; linarith, ?_⟩
    rw [not_le, lt_abs] at h
    rcases h with h | h
    · refine ⟨round (centre a q) + 1, ?_⟩
      rw [hc, abs_le]; push_cast
      constructor <;> linarith
    · refine ⟨round (centre a q), ?_⟩
      rw [hc, abs_le]
      constructor <;> linarith

/-- The bet on the two most likely horses, when all the others are rare compared with them. -/
theorem two_horse_horizon : ∃ M : ℝ, 1 ≤ M ∧ ∀ (m : ℕ) (p o : Fin m → ℝ) (u v : Fin m),
    3 ≤ m → u ≠ v → (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → p v ≤ p u →
    M * (1 - p u - p v) < p v →
    ∃ n ∈ horizons p o, rarity p u v ^ (-(1 / 3) : ℝ) / 40 ≤ n := by
  obtain ⟨C, hC, hsuf⟩ := pair_sufficient
  obtain ⟨V₀, hV₀, hpk⟩ := exists_div_le_peak hC (e := 1 / 16) (by norm_num)
  set K : ℝ := 160 * V₀ with hK
  refine ⟨2 * K ^ 2, by nlinarith, fun m p o u v hm huv hp h1 ho hvu hM => ?_⟩
  have hr0 := rest_pos hm hp h1 huv
  obtain ⟨a0, a1⟩ := rarity_pos hm hp h1 huv
  obtain ⟨q0, q1⟩ := rpow_neg_third a0
  have hpu := hp u
  have hpv := hp v
  set r := 1 - p u - p v with hr
  have hrar : rarity p u v = (p v + r) * r ^ 2 := by rw [rarity, ← hr, hr]; ring
  set Q := rarity p u v ^ (-(1 / 3) : ℝ) with hQ
  rw [hrar] at q1
  have hK1 : 160 ≤ K := by linarith
  have hK2 : 160 ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
  have hr2 : r < 1 / 4 := by nlinarith
  have hrv : r ≤ p v := by nlinarith
  set q := p v / (1 - r) with hq
  have h1r : 0 < 1 - r := by linarith
  have hqv : p v = (1 - r) * q := by rw [hq]; field_simp
  have hqu : p u = (1 - r) * (1 - q) := by rw [mul_sub, ← hqv, hr]; ring
  have hqpos : 0 < q := by positivity
  have hqhalf : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ h1r, hr]; linarith
  have hq1 : p v ≤ q := by rw [hqv]; exact mul_le_of_le_one_left hqpos.le (by linarith)
  have hq2 : 3 / 4 * q ≤ p v := by rw [hqv]; gcongr; linarith
  -- `Q` is large compared with `1 / q`
  have hQq : K ≤ Q * q := by
    have e1 : 2 * K ^ 2 * r ≤ q := hM.le.trans hq1
    have e2 : 1 ≤ Q ^ 3 * (2 * q * r ^ 2) := by
      rw [← q1]; gcongr; linarith
    have e3 : (2 * K ^ 2 * r) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    have e4 : 4 * K ^ 4 ≤ 2 * (Q * q) ^ 3 := by
      calc 4 * K ^ 4 = 4 * K ^ 4 * 1 := by ring
        _ ≤ 4 * K ^ 4 * (Q ^ 3 * (2 * q * r ^ 2)) := by gcongr
        _ = 2 * Q ^ 3 * q * (2 * K ^ 2 * r) ^ 2 := by ring
        _ ≤ 2 * Q ^ 3 * q * q ^ 2 := by gcongr
        _ = _ := by ring
    have e5 : K ^ 3 * 1 ≤ K ^ 3 * (2 * K) := by gcongr; linarith
    linarith
  obtain ⟨n, n1, n2, k, hk⟩ := exists_good_phase hqpos hqhalf ⌈Q / 40⌉₊
  have c1 := Nat.le_ceil (Q / 40)
  have c2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ Q / 40)
  have n1' : Q / 40 ≤ n := c1.trans (by exact_mod_cast n1)
  have n3 : (n : ℝ) ≤ Q / 20 := by
    have t1 : 1 / (4 * q) ≤ Q / 640 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have t2 : 2 ≤ Q / 80 := by nlinarith
    linarith
  refine ⟨n, ?_, n1'⟩
  set V := (n : ℝ) * (q * (1 - q)) with hV
  have hnV : (n : ℝ) * q / 2 ≤ V := by
    rw [hV]
    have : (n : ℝ) * q * (1 / 2) ≤ n * q * (1 - q) := by gcongr; linarith
    linarith
  have hVn : V ≤ n * q := by
    rw [hV]; gcongr; exact mul_le_of_le_one_right hqpos.le (by linarith)
  have hVV : V₀ ≤ V := by
    have : Q / 40 * q ≤ n * q := by gcongr
    linarith
  have hVpos : 0 < V := by linarith
  have hppos := peak_pos hVpos
  have hdiv := hpk V hVV
  have hbig : 1 / 16 * peak V ≤ peak V * (1 / 2 - |k - centre n q|) - C / V := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 8 ≤ 1 / 2 - |k - centre n q|)
      hppos.le
    linarith
  have hnr : n * r ≤ 1 / 16 * peak V := by
    have hs : 0 < √(2 * π * V) := sqrt_pos.mpr (by have := pi_pos; positivity)
    have e0 : (n * r * √(2 * π * V)) ^ 2 ≤ (1 / 16) ^ 2 := by
      rw [mul_pow, sq_sqrt (by have := pi_pos; positivity)]
      calc (n * r) ^ 2 * (2 * π * V) ≤ (n * r) ^ 2 * (2 * 4 * (n * q)) := by
            gcongr; exact pi_lt_four.le
        _ = 8 * ((n : ℝ) ^ 3 * (q * r ^ 2)) := by ring
        _ ≤ 8 * ((Q / 20) ^ 3 * (4 / 3 * (p v + r) * r ^ 2)) := by gcongr; linarith
        _ = 8 * (4 / 3) / 8000 * (Q ^ 3 * ((p v + r) * r ^ 2)) := by ring
        _ ≤ (1 / 16) ^ 2 := by rw [q1]; norm_num
    have e1 := le_of_sq_le_sq e0 (by norm_num)
    rw [peak, ← mul_div_assoc, mul_one, le_div_iff₀ hs]
    exact e1
  have hppos2 : peak V ≤ 1 / 2 := peak_le_half (hV₀.trans hVV)
  refine pairHorizons_subset p o v u <| hsuf m n p o v u r q k (fun i => (hp i).le) h1 ho
    huv.symm hr0.le (by linarith) hqpos.le
    (by linarith) hqv hqu (hV₀.trans hVV) ?_ (le_trans (by positivity) hbig) ?_
  · have e : (n : ℝ) * q - k = (centre n q - k) + (1 - 2 * q) / 6 := by rw [centre]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ (1 - 2 * q) / 6)]
    linarith
  · set b := peak V * (1 / 2 - |k - centre n q|) - C / V with hb
    have hbhalf : b ≤ 1 / 2 := by
      have t1 : peak V * (1 / 2 - |k - centre n q|) ≤ 1 / 2 * 1 :=
        mul_le_mul hppos2 (by linarith [abs_nonneg ((k : ℝ) - centre n q)]) (by linarith)
          (by norm_num)
      have t2 : 0 < C / V := by positivity
      linarith
    calc n * r * (1 / 2 + b) ≤ n * r * 1 := by gcongr; linarith
      _ ≤ b := by linarith

/-- The lower half of the uniform law. -/
theorem uniform_lower : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (p o : Fin m → ℝ) (u v : Fin m), 3 ≤ m →
    u ≠ v → (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → p v ≤ p u →
    BddAbove (horizons p o) →
    c * rarity p u v ^ (-(1 / 3) : ℝ) ≤ 1 + (lastHorizon p o : ℝ) := by
  obtain ⟨M, hM, h⟩ := two_horse_horizon
  refine ⟨1 / (40 * (M + 1)), by positivity, fun m p o u v hm huv hp h1 ho hvu hb => ?_⟩
  have hr0 := rest_pos hm hp h1 huv
  obtain ⟨a0, a1⟩ := rarity_pos hm hp h1 huv
  obtain ⟨q0, q1⟩ := rpow_neg_third a0
  set Q := rarity p u v ^ (-(1 / 3) : ℝ) with hQ
  rcases lt_or_ge (M * (1 - p u - p v)) (p v) with hc | hc
  · obtain ⟨n, hn, hle⟩ := h m p o u v hm huv hp h1 ho hvu hc
    have h2 : (n : ℝ) ≤ lastHorizon p o := by exact_mod_cast le_csSup hb hn
    have h3 : 1 / (40 * (M + 1)) * Q ≤ 1 / 40 * Q := by gcongr; linarith
    linarith
  · have hpv := hp v
    have he : 0 < 1 - p u := by linarith
    refine le_trans ?_ (favourite_horizon hp h1 ho hb u he)
    set e := 1 - p u with hedef
    have h2 : e ≤ (M + 1) * (e - p v) := by linarith
    have h3 : Q * e ≤ M + 1 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have h4 : e ^ 2 ≤ ((M + 1) * (e - p v)) ^ 2 := pow_le_pow_left₀ he.le h2 2
      calc (Q * e) ^ 3 = Q ^ 3 * e * e ^ 2 := by ring
        _ ≤ Q ^ 3 * e * ((M + 1) * (e - p v)) ^ 2 := by gcongr
        _ = (M + 1) ^ 2 * (Q ^ 3 * (e * (e - p v) ^ 2)) := by ring
        _ = (M + 1) ^ 2 := by
            have : Q ^ 3 * (e * (e - p v) ^ 2) = 1 := q1
            rw [this, mul_one]
        _ ≤ (M + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end HorizonLawUndefeatedHorseRaceBets
