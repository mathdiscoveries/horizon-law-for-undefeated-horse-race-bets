/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.EdgeUpper
public import HorizonLawUndefeatedHorseRaceBets.EdgeLower

/-!
# The limit constant at an edge of the simplex

For a fixed number `m ≥ 3` of horses and a fixed `q` in `(0, 1)`, two horses have the probabilities
`(1 - r) q` and `(1 - r) (1 - q)`. When `r` tends to `0` along a sequence, `r ^ 2 N ^ 3` tends to
`4 d(q) ^ 2 / (2 π q (1 - q))` for the last horizon `N` (Section 7 of the written proof). The
limit is the same when only bets on the two horses are examined.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real Filter Topology

variable {m : ℕ}

/-- The limit at an edge for the last element of any set `S j` between the horizons of the bets on
`u` and `v` alone and all horizons. -/
theorem edge_limit_of_subset {u v : Fin m} {q : ℝ} (hm : 3 ≤ m) (huv : u ≠ v) (h0 : 0 < q)
    (h1 : q < 1)
    {r : ℕ → ℝ} {p o : ℕ → Fin m → ℝ} (hp : ∀ j i, 0 < p j i) (hsum : ∀ j, ∑ i, p j i = 1)
    (ho : ∀ j i, 0 < o j i) (hu : ∀ j, p j u = (1 - r j) * q)
    (hv : ∀ j, p j v = (1 - r j) * (1 - q)) (hr : Tendsto r atTop (𝓝 0))
    {S : ℕ → Set ℕ} (hS1 : ∀ j, pairHorizons (p j) (o j) u v ⊆ S j)
    (hS2 : ∀ j, S j ⊆ horizons (p j) (o j)) :
    Tendsto (fun j => r j ^ (2 / 3 : ℝ) * ((sSup (S j) : ℕ) : ℝ)) atTop
      (𝓝 ((2 * edgeDepth q) ^ (2 / 3 : ℝ) * (2 * π * q * (1 - q)) ^ (-(1 / 3) : ℝ))) := by
  have hpi := pi_pos
  have h1q : 0 < 1 - q := by linarith
  have hw0 : 0 < q * (1 - q) := mul_pos h0 h1q
  have hd3 := third_le_edgeDepth h0 h1
  have hr0 : ∀ j, 0 < r j := fun j => by
    have := rest_pos hm (hp j) (hsum j) huv
    rw [hu, hv] at this
    linarith
  have hcube : Tendsto (fun j => r j ^ 2 * ((sSup (S j) : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (4 * edgeDepth q ^ 2 / (2 * π * (q * (1 - q))))) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨s1, hs1, hup⟩ := edge_upper h0 h1 (half_pos he)
    obtain ⟨s2, hs2, hlow⟩ := edge_lower h0 h1 (half_pos he)
    filter_upwards [hr.eventually (gt_mem_nhds hs1), hr.eventually (gt_mem_nhds hs2)] with j j1 j2
    have hbdd := (horizons_bddAbove hm (hp j) (hsum j) (ho j)).mono (hS2 j)
    obtain ⟨n, hn, hn2⟩ := hlow m (p j) (o j) u v (r j) huv (hp j) (hsum j) (ho j) (hu j) (hv j)
      (hr0 j) j2
    have hmem : sSup (S j) ∈ S j := Nat.sSup_mem ⟨n, hS1 j hn⟩ hbdd
    have h2 := hup m (p j) (o j) u v (r j) _ huv (hp j) (hsum j) (ho j) (hu j) (hv j) (hr0 j) j1
      (hS2 j hmem)
    have h3 : (n : ℝ) ≤ sSup (S j) := by exact_mod_cast le_csSup hbdd (hS1 j hn)
    have h4 : r j ^ 2 * (n : ℝ) ^ 3 ≤ r j ^ 2 * ((sSup (S j) : ℕ) : ℝ) ^ 3 := by gcongr
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hroot := hcube.rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
  have e1 : (fun j => (r j ^ 2 * ((sSup (S j) : ℕ) : ℝ) ^ 3) ^ (1 / 3 : ℝ)) =
      fun j => r j ^ (2 / 3 : ℝ) * ((sSup (S j) : ℕ) : ℝ) := by
    funext j
    rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_natCast,
      ← rpow_mul (hr0 j).le, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have e2 : (4 * edgeDepth q ^ 2 / (2 * π * (q * (1 - q)))) ^ (1 / 3 : ℝ) =
      (2 * edgeDepth q) ^ (2 / 3 : ℝ) * (2 * π * q * (1 - q)) ^ (-(1 / 3) : ℝ) := by
    have hd0 : 0 ≤ 2 * edgeDepth q := by linarith
    have hx : 0 ≤ 2 * π * q * (1 - q) := by positivity
    rw [show 4 * edgeDepth q ^ 2 / (2 * π * (q * (1 - q))) =
      (2 * edgeDepth q) ^ 2 * (2 * π * q * (1 - q))⁻¹ by rw [div_eq_mul_inv]; ring_nf,
      mul_rpow (by positivity) (inv_nonneg.mpr hx), ← rpow_natCast, ← rpow_mul hd0, inv_rpow hx,
      rpow_neg hx]
    norm_num
  rw [e1, e2] at hroot
  exact hroot

/-- The limit at an edge, for the two designated horses `u` and `v`. -/
theorem edge_limit {u v : Fin m} {q : ℝ} (hm : 3 ≤ m) (huv : u ≠ v) (h0 : 0 < q) (h1 : q < 1)
    {r : ℕ → ℝ} {p o : ℕ → Fin m → ℝ} (hp : ∀ j i, 0 < p j i) (hsum : ∀ j, ∑ i, p j i = 1)
    (ho : ∀ j i, 0 < o j i) (hu : ∀ j, p j u = (1 - r j) * q)
    (hv : ∀ j, p j v = (1 - r j) * (1 - q)) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => r j ^ (2 / 3 : ℝ) * (lastHorizon (p j) (o j) : ℝ)) atTop
      (𝓝 ((2 * edgeDepth q) ^ (2 / 3 : ℝ) * (2 * π * q * (1 - q)) ^ (-(1 / 3) : ℝ))) :=
  edge_limit_of_subset hm huv h0 h1 hp hsum ho hu hv hr
    (fun j => pairHorizons_subset (p j) (o j) u v) fun _ => subset_rfl

/-- The limit at an edge when only the bets on `u` and `v` are examined. This is the remark in
Section 9 of the written proof that their last horizon agrees with `N(p)` to leading order. -/
theorem pair_edge_limit {u v : Fin m} {q : ℝ} (hm : 3 ≤ m) (huv : u ≠ v) (h0 : 0 < q) (h1 : q < 1)
    {r : ℕ → ℝ} {p o : ℕ → Fin m → ℝ} (hp : ∀ j i, 0 < p j i) (hsum : ∀ j, ∑ i, p j i = 1)
    (ho : ∀ j i, 0 < o j i) (hu : ∀ j, p j u = (1 - r j) * q)
    (hv : ∀ j, p j v = (1 - r j) * (1 - q)) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => r j ^ (2 / 3 : ℝ) * ((sSup (pairHorizons (p j) (o j) u v) : ℕ) : ℝ)) atTop
      (𝓝 ((2 * edgeDepth q) ^ (2 / 3 : ℝ) * (2 * π * q * (1 - q)) ^ (-(1 / 3) : ℝ))) :=
  edge_limit_of_subset hm huv h0 h1 hp hsum ho hu hv hr (fun _ => subset_rfl)
    fun j => pairHorizons_subset (p j) (o j) u v

end HorizonLawUndefeatedHorseRaceBets
