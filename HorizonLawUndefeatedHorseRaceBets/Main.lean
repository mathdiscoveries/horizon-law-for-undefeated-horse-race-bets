/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Invariance
public import HorizonLawUndefeatedHorseRaceBets.Multinomial
public import HorizonLawUndefeatedHorseRaceBets.LowerBound
public import HorizonLawUndefeatedHorseRaceBets.EdgeLimit

/-!
# The multinomial law and the horizon law

The two main theorems, with the statements of `Challenge.lean`, assembled from the library: the
invariance under relisting and odds, the rotation by `q`, the two uniform bounds and the limit at an
edge.
-/

@[expose] public section

namespace HorizonLawUndefeatedHorseRaceBets

open Filter Topology

/-- The win counts are multinomial. For positive win probabilities with sum `1`, the records of `n`
races have positive probabilities with sum `1`, the win counts of a record add up to `n`, and for
natural numbers `k i` with sum `n` the probability that every horse `i` wins exactly `k i` races is
`n! / ∏ i, (k i)! * ∏ i, p i ^ k i`. -/
theorem winCount_multinomial {m : ℕ} (n : ℕ) (p : Fin m → ℝ) (hpos : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    (∀ w : Fin n → Fin m, 0 < recordProb p w ∧ ∑ i, winCount w i = n) ∧
    ∑ w : Fin n → Fin m, recordProb p w = 1 ∧
    ∀ k : Fin m → ℕ, ∑ i, k i = n →
      ∑ w : Fin n → Fin m, (if winCount w = k then recordProb p w else 0) =
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i, p i ^ k i :=
  winCount_multinomial_aux p hpos hsum

/-- The horizon law for undefeated bets. Throughout, a race has `m ≥ 3` horses, with positive win
probabilities `p i` that add up to `1` and positive odds.

1. The set of horizons with an undefeated bet, and so the last horizon `N(p)`, depends neither on
   the odds nor on the order in which the horses are listed: relisting the horses by a permutation
   `σ` and replacing the odds `o` by any positive odds `o'` changes nothing.
2. For `0 < q < 1` the minimum in the definition of `d(q)` is attained, `d(q) = 1/2` if `q` is
   irrational or `q = 1/2`, and `d(q) ≥ 1/3` always.
3. There are constants `0 < c ≤ C`, the same for all `m` and `p`, such that for every `p` in
   decreasing order `N(p)` is finite and `c Q(p) ≤ 1 + N(p) ≤ C Q(p)`.
4. Fix `m`, two different horses `u` and `v`, and `0 < q < 1`. Let `p j` be a sequence of
   probability vectors that give `u` and `v` the probabilities `(1 - r j) q` and
   `(1 - r j) (1 - q)`, so that the other `m - 2` horses share the total `r j` in any way, which may
   change with `j`. The odds may change with `j` too. If `r j → 0`, then each `N(p j)` is finite
   and
   `(r j) ^ (2/3) N(p j) → (2 d(q)) ^ (2/3) (2 π q (1 - q)) ^ (-1/3)`. -/
theorem uniform_last_horizon :
    (∀ (m : ℕ) (p o o' : Fin m → ℝ) (σ : Equiv.Perm (Fin m)), 3 ≤ m →
      (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → (∀ i, 0 < o' i) →
      horizons (p ∘ σ) o' = horizons p o ∧ lastHorizon (p ∘ σ) o' = lastHorizon p o) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      (∃ t ∈ orbitClosure q,
        (∀ s ∈ orbitClosure q, ‖t - (((1 - 2 * q) / 6 : ℝ) : UnitAddCircle)‖ ≤
          ‖s - (((1 - 2 * q) / 6 : ℝ) : UnitAddCircle)‖) ∧
        edgeDepth q = 1 / 2 - ‖t - (((1 - 2 * q) / 6 : ℝ) : UnitAddCircle)‖) ∧
      (Irrational q ∨ q = 1 / 2 → edgeDepth q = 1 / 2) ∧
      1 / 3 ≤ edgeDepth q) ∧
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (m : ℕ) (hm : 3 ≤ m) (p o : Fin m → ℝ),
        (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, 0 < o i) → Antitone p →
        BddAbove (horizons p o) ∧
        c * horizonScale hm p ≤ 1 + (lastHorizon p o : ℝ) ∧
        1 + (lastHorizon p o : ℝ) ≤ C * horizonScale hm p) ∧
    (∀ (m : ℕ) (u v : Fin m) (q : ℝ), 3 ≤ m → u ≠ v → 0 < q → q < 1 →
      ∀ (r : ℕ → ℝ) (p o : ℕ → Fin m → ℝ),
        (∀ j i, 0 < p j i) → (∀ j, ∑ i, p j i = 1) → (∀ j i, 0 < o j i) →
        (∀ j, p j u = (1 - r j) * q) → (∀ j, p j v = (1 - r j) * (1 - q)) →
        Tendsto r atTop (𝓝 0) →
        (∀ j, BddAbove (horizons (p j) (o j))) ∧
        Tendsto (fun j => (r j) ^ (2 / 3 : ℝ) * (lastHorizon (p j) (o j) : ℝ)) atTop
          (𝓝 ((2 * edgeDepth q) ^ (2 / 3 : ℝ) *
            (2 * Real.pi * q * (1 - q)) ^ (-(1 / 3) : ℝ)))) := by
  refine ⟨fun m p o o' σ _ _ _ ho ho' => ?_, fun q h0 h1 => ?_, ?_, ?_⟩
  · have h := horizons_comp_perm ho ho' p σ
    exact ⟨h, by rw [lastHorizon, lastHorizon, h]⟩
  · obtain ⟨t, ht, h2, h3⟩ := edgeDepth_attained q
    exact ⟨⟨t, ht, h2, h3⟩, edgeDepth_eq_half, third_le_edgeDepth h0 h1⟩
  · obtain ⟨C, hC, hup⟩ := uniform_upper
    obtain ⟨c, hc, hlow⟩ := uniform_lower
    refine ⟨min c C, C, lt_min hc hC, min_le_right _ _, fun m hm p o hp h1 ho hanti => ?_⟩
    have huv : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
    have hvu : p ⟨1, by omega⟩ ≤ p ⟨0, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    have hle : ∀ i : Fin m, i ≠ ⟨0, by omega⟩ → p i ≤ p ⟨1, by omega⟩ := fun i hi =>
      hanti (Fin.mk_le_of_le_val (by
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        omega))
    obtain ⟨hb, h2⟩ := hup m p o _ _ hm huv hp h1 ho hvu hle
    refine ⟨hb, le_trans ?_ (hlow m p o _ _ hm huv hp h1 ho hvu hb), h2⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _)
      (rpow_neg_third (rarity_pos hm hp h1 huv).1).1.le
  · intro m u v q hm huv h0 h1 r p o hp hsum ho hu hv hr
    exact ⟨fun j => horizons_bddAbove hm (hp j) (hsum j) (ho j),
      edge_limit hm huv h0 h1 hp hsum ho hu hv hr⟩

end HorizonLawUndefeatedHorseRaceBets
