/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The last horizon with an undefeated bet in a horse race

A race has `m` horses, numbered by `Fin m`, and `n` independent races are run. A record
`w : Fin n → Fin m` lists the winners. A bet divides the wealth among the horses, and zero stakes
are allowed. This file holds the definitions and the two
statements, whose proofs are placeholders here.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Filter Topology

/-- The vector `b` is a bet: a point of the closed simplex. The stakes are nonnegative, zero is
allowed, and they add up to `1`. -/
def IsBet {m : ℕ} (b : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1

/-- The number of races won by horse `i` in the record `w`, where `w t` is the winner of race `t`.
This is `N_i`. -/
def winCount {m n : ℕ} (w : Fin n → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun t => w t = i).card

/-- The probability of the record `w` when the races are independent and horse `i` wins each race
with probability `p i`: the product of the probabilities of the winners. -/
def recordProb {m n : ℕ} (p : Fin m → ℝ) (w : Fin n → Fin m) : ℝ :=
  ∏ t, p (w t)

/-- The final wealth `W_b = ∏ i, (b i * o i) ^ N_i` of a bettor who starts from one unit and stakes
the fraction `b i` of current wealth on horse `i` in every race, at odds `o i`. The exponents are
natural numbers, so `0 ^ 0 = 1`. -/
def finalWealth {m n : ℕ} (o b : Fin m → ℝ) (w : Fin n → Fin m) : ℝ :=
  ∏ i, (b i * o i) ^ winCount w i

/-- The probability `P(W_c > W_b)` that the bet `c` ends `n` races with strictly more wealth than
the bet `b`, on the same race results: the total probability of the records on which this happens.
Ties are not counted. -/
def beatProb {m : ℕ} (n : ℕ) (p o b c : Fin m → ℝ) : ℝ :=
  ∑ w : Fin n → Fin m, if finalWealth o b w < finalWealth o c w then recordProb p w else 0

/-- The bet `b` is undefeated at horizon `n`: every bet `c` in the closed simplex beats it with
probability at most `1 / 2`. -/
def Undefeated {m : ℕ} (n : ℕ) (p o b : Fin m → ℝ) : Prop :=
  ∀ c : Fin m → ℝ, IsBet c → beatProb n p o b c ≤ 1 / 2

/-- The horizons `n ≥ 1` at which at least one bet in the closed simplex is undefeated. -/
def horizons {m : ℕ} (p o : Fin m → ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∃ b : Fin m → ℝ, IsBet b ∧ Undefeated n p o b}

/-- The last horizon `N(p)` with an undefeated bet: the supremum of `horizons p o` in `ℕ`. It is `0`
when there is no such horizon. Lean also gives the value `0` to the supremum of an unbounded set of
natural numbers, so `uniform_last_horizon` proves, wherever it bounds `lastHorizon` or takes its
limit, that `horizons p o` is bounded above. -/
def lastHorizon {m : ℕ} (p o : Fin m → ℝ) : ℕ :=
  sSup (horizons p o)

/-- The set `D(q)`: the closure in the circle `ℝ / ℤ` of the classes of `q, 2 q, 3 q, …`. The index
`n` starts at `0`, so the multiples are `(n + 1) q`. -/
def orbitClosure (q : ℝ) : Set UnitAddCircle :=
  closure (Set.range fun n : ℕ => ((((n : ℝ) + 1) * q : ℝ) : UnitAddCircle))

/-- The number `d(q) = 1/2 - min_{t ∈ D(q)} dist(t - (1 - 2 q) / 6, ℤ)`. The norm of the class of a
real number `x` in `ℝ / ℤ` is the distance from `x` to the nearest integer. The minimum is written
as an infimum, and `uniform_last_horizon` proves that it is attained for `0 < q < 1`. -/
def edgeDepth (q : ℝ) : ℝ :=
  1 / 2 - ⨅ t : orbitClosure q, ‖(t : UnitAddCircle) - (((1 - 2 * q) / 6 : ℝ) : UnitAddCircle)‖

/-- The scale `Q(p) = ((1 - p_1) (1 - p_1 - p_2) ^ 2) ^ (-1/3)` for `m ≥ 3` horses. The horses `1`
and `2` of the text are the indices `0` and `1`, and `p` is meant to be in decreasing order. -/
def horizonScale {m : ℕ} (hm : 3 ≤ m) (p : Fin m → ℝ) : ℝ :=
  ((1 - p ⟨0, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hm)⟩) *
    (1 - p ⟨0, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hm)⟩ - p ⟨1, Nat.lt_of_succ_lt hm⟩) ^ 2) ^
      (-(1 / 3) : ℝ)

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
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i, p i ^ k i := by
  sorry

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
  sorry

end HorizonLawUndefeatedHorseRaceBets
