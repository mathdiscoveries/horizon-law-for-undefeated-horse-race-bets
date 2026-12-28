# Formalization Status (`HorizonLawUndefeatedHorseRaceBets`)

**Remaining barriers: 0. Neither compared theorem has an external hypothesis.**

Both compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only the
axioms `propext`, `Classical.choice` and `Quot.sound`. The placeholders in `Challenge.lean` are the
statements for the comparator.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `winCount_multinomial` | proved | `Multinomial`, `Main` |
| 2 | `uniform_last_horizon`, part 1 (odds and order) | proved | `Invariance`, `Main` |
| 2 | `uniform_last_horizon`, part 2 (the number `d(q)`) | proved | `Rotation`, `Main` |
| 2 | `uniform_last_horizon`, part 3 (the two-sided bound) | proved | `UpperBound`, `LowerBound`, `Main` |
| 2 | `uniform_last_horizon`, part 4 (the limit constant) | proved | `EdgeUpper`, `EdgeLower`, `EdgeLimit`, `Main` |

The written proof cites the central limit theorem, Poisson convergence, the Berry–Esseen theorem and the
density of the orbit of an irrational rotation. The Lean proof does not need the first three, and it proves
the fourth.

The closest earlier results are background. Robert M. Bell and Thomas M. Cover treat bettors who may randomize
their starting capital: *Competitive optimality of logarithmic investment* (1980,
https://doi.org/10.1287/moor.5.2.161), Theorem 1 and Corollary 2, and *Game-theoretic optimal portfolios* (1988,
https://doi.org/10.1287/mnsc.34.6.724), Theorems 1 and 4. Neither is a hypothesis of a compared theorem, and the
Lean proof uses neither.

## Outside the compared statements

- The constants `c` and `C` of part 3 are not given as numbers, so the theorem does not determine `N(p)` for a
  given `p`.
- Part 4 has a fixed `q`. No rate of convergence and no uniformity in `q` is claimed.
- Computer searches for undefeated bets at particular `p` are not formalized. The proof does not use them.
