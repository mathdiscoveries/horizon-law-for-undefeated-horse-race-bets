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
are allowed. This file holds the definitions.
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

end HorizonLawUndefeatedHorseRaceBets
