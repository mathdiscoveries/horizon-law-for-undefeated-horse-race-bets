# Horizon law for undefeated horse-race bets (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A race has `m ≥ 3` horses. Horse `i` wins with probability `p_i > 0`, where `p_1 + … + p_m = 1`, and
`n` independent races are run. A bettor stakes the fraction `b_i ≥ 0` of current wealth on horse `i` in
every race, where `b_1 + … + b_m = 1`, at fixed odds `o_i > 0`. If horse `i` wins `N_i` races, one unit
grows to `W_b = ∏ (b_i o_i)^(N_i)`, with `0^0 = 1`.

A bet `b` is *undefeated* at horizon `n` if `P(W_c > W_b) ≤ 1/2` for every bet `c`. Both bettors see the
same results, and a tie is not a win for `c`. Let `N(p)` be the last horizon `n ≥ 1` at which some bet is
undefeated, and `N(p) = 0` if there is none. This package proves how large `N(p)` is.

- **For every race.** Let `p` be in decreasing order and `Q(p) = ((1 - p_1)(1 - p_1 - p_2)^2)^(-1/3)`.
  Then `c Q(p) ≤ 1 + N(p) ≤ C Q(p)`, with constants `0 < c ≤ C` that depend on neither `m` nor `p`.
- **When all but two horses are rare.** Fix `m ≥ 3` and `0 < q < 1`. Give two horses the probabilities
  `(1 - r) q` and `(1 - r)(1 - q)`, and let the others share `r` in any way. As `r → 0`,
  `r^(2/3) N(p) → (2 d(q))^(2/3) (2 π q (1 - q))^(-1/3)`.

Here `d(q) = 1/2 - min dist(t - (1 - 2q)/6, ℤ)`, where `t` runs over the closure `D(q)` of the classes of
`q, 2q, 3q, …` in `ℝ/ℤ`. So the limit depends on the multiples of `q` modulo `1`: `d(q) = 1/2` if `q` is
irrational or `q = 1/2`, and `d(q) ≥ 1/3` for all `q` in `(0, 1)`.

## Scope and Verified Claims

The package proves **2 of 2** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. There is no `sorry` outside `Challenge.lean` and no
`native_decide`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`, and no cited theorem
is a hypothesis. `Verify.lean` prints the axioms of 259 theorems, and `Sanity.lean` has 37 public
theorems.

1. `winCount_multinomial`. For positive win probabilities with sum `1`, every record of `n` winners has
   positive probability and win counts that add up to `n`, the probabilities of the records add up to `1`,
   and for natural numbers `k_i` with sum `n` the probability that every horse `i` wins exactly `k_i`
   races is `n!/(∏ k_i!) · ∏ p_i^(k_i)`.
2. `uniform_last_horizon`. For `m ≥ 3` horses with positive win probabilities that add up to `1` and
   positive odds:
   1. the set of horizons with an undefeated bet, and so `N(p)`, depends neither on the odds nor on the
      order in which the horses are listed;
   2. for `0 < q < 1` the minimum in the definition of `d(q)` is attained, `d(q) = 1/2` if `q` is
      irrational or `q = 1/2`, and `d(q) ≥ 1/3`;
   3. there are constants `0 < c ≤ C`, the same for all `m`, `p` and odds, such that for every `p` in
      decreasing order `N(p)` is finite and `c Q(p) ≤ 1 + N(p) ≤ C Q(p)`;
   4. for fixed `m`, two different horses `u` and `v`, a fixed `q` in `(0, 1)`, and probability vectors
      `p^(j)` that give `u` and `v` the probabilities `(1 - r_j) q` and `(1 - r_j)(1 - q)` with `r_j → 0`,
      every `N(p^(j))` is finite and the limit above holds. The odds may change with `j`.

The constants `c` and `C` are not given as numbers. No rate of convergence is proved in part 4.

## How the proof goes

- *Undefeated bets are medians.* A bet `b` is undefeated at horizon `n` exactly when every open
  half-space whose boundary contains `n b` has probability at most `1/2` for the win counts. This
  condition survives when horses are merged, so upper bounds reduce to three horses.
- *Counting with a sign integral.* For an integer linear functional `L` of the win counts and an integer
  `k`, the difference `P(L > k) - P(L < k)` is the integral over `(-π, π]` of
  `Im E[exp(i t (L - k))] cot(t/2) / (2π)`. This gives an expansion of the difference with a uniform
  error, and the binomial expansion behind the constant `d(q)`.
- *Upper bound, rarest of three horses seldom.* Let `c` be the probability of the rarest horse, and
  `q` the conditional probability of the second one when the rarest loses. For bounded `n c` and
  sufficiently large `n q (1 - q)`, the condition in all directions makes the mean of an odd smooth
  function small. The expansion of that function to third order shows that `n c` is close to the coordinate
  of the median point for the rarest horse. This gives a lower bound for the absolute value of the third
  moment about that coordinate. The same expansion gives an upper bound, and the two together bound
  `n q (n c)^2`.
- *Upper bound, rarest of three horses often.* Four integer directions give four approximate equations
  that contradict each other. The cause is again the skewness of the rarest coordinate.
- *Lower bound.* Let `p` be in decreasing order. If `p_2` is at most a fixed multiple of `1 - p_1 - p_2`,
  the proof uses the horizon `⌊1/(2(1 - p_1))⌋`. If this number is positive, the bet on the favourite
  alone is undefeated there. If it is `0`, the summand `1` in `1 + N(p)` is enough. Otherwise a bet on the
  two likeliest horses is undefeated at one of two horizons, chosen so that `n q - (1 - 2q)/6` is not
  close to a half-integer.
- *The constant.* When `r` is small, a horizon with an undefeated bet satisfies the criterion for bets on
  the two likely horses, up to a small error. The best horizons are those for which `n q - (1 - 2q)/6` is
  near an integer. The orbit of the rotation by `q` decides how near it can be. The orbit visits every
  fixed neighbourhood of each point of `D(q)` with bounded gaps.

`sources/lean-proof.md` compares the Lean proof with the written proof step by step.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `HorizonLawUndefeatedHorseRaceBets/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Records.lean`, `HalfSpace.lean`, `Invariance.lean`, `Multinomial.lean`: records of races, medians and
  merging, odds and order, and the multinomial law.
- `Lattice.lean`, `Gauss.lean`, `OneRace.lean`, `Edgeworth.lean`, `Binomial.lean`: the sign integral and the
  uniform expansions.
- `Triple.lean`, `RangeLarge.lean`, `BinomialMean.lean`, `SignIntegral.lean`, `SmallExpansion.lean`,
  `RangeSmall.lean`, `Grouping.lean`, `UpperBound.lean`: the upper bound.
- `TwoHorses.lean`, `PairCriterion.lean`, `LowerBound.lean`: bets on one or two horses and the lower bound.
- `Rotation.lean`, `EdgeTools.lean`, `EdgeUpper.lean`, `EdgeLower.lean`, `EdgeLimit.lean`: the rotation by `q`
  and the limit constant.
- `Main.lean`: the two compared theorems.
- `Supplement.lean`, `Examples.lean`: lemmas of the written proof in their full form, and small examples.
- `Verify.lean`, `Sanity.lean`: printed axioms, and tests of the hypotheses and definitions.

## Encoding Conventions

- Horses are the elements of `Fin m` and races those of `Fin n`, so both are numbered from `0`. A record is
  a function `Fin n → Fin m`, and its probability is the product of the probabilities of the winners.
- `lastHorizon` is a supremum in the natural numbers. Lean gives it the value `0` when the set is unbounded,
  so parts 3 and 4 of `uniform_last_horizon` also prove that the set of horizons is bounded above.
- `orbitClosure q` is `D(q)`, a subset of Mathlib's `UnitAddCircle`. The norm there is the distance to the
  nearest integer.
- `edgeDepth q` is `d(q)`, written with an infimum. Part 2 proves that the minimum is attained.
- `horizonScale` is `Q(p)`. It uses the first two entries of `p` and is meant for `p` in decreasing order.

## Prior Work and Antecedents

- **Robert M. Bell and Thomas M. Cover** (1980), *"Competitive optimality of logarithmic investment"* (`https://doi.org/10.1287/moor.5.2.161`) — Theorem 1 and Corollary 2, p. 164; Mathematics of Operations Research 5(2), 1980, Zbl 0442.90120. Suppose that the largest expected log wealth is finite. The bettor who attains it, with capital multiplied by an independent uniform variable on [0,2], is not beaten with probability above 1/2. For this bet without the randomization the bound is 1/c for the probability that a rival reaches c times its wealth, and at c = 1 it says nothing about a majority.
- **Robert M. Bell and Thomas M. Cover** (1988), *"Game-theoretic optimal portfolios"* (`https://doi.org/10.1287/mnsc.34.6.724`) — Theorems 1 and 4 and conclusion, p. 733; Management Science 34(6), 1988, Zbl 0649.90014. Sequential portfolios and fair randomization for general payoffs. The theorem on pure strategies has a condition on the derivative that the strict majority test does not satisfy.
- **Omri Tal and Tat Dat Tran** (2020), *"Adaptive Bet-Hedging Revisited: Considerations of Risk and Time Horizon"* (`https://arxiv.org/abs/2003.06793`) — Section 2.2, Appendix G and Proposition 3. A finite game with two environments and randomized starting sizes. Section 2.2 also compares two fixed strategies without a random factor, by which of them is more likely to end ahead. It states no last horizon.
- **Christopher D. Long** (2026), *"Exact Finite-Horizon Quantile Kelly for Repeated Multi-Outcome Events"* (`https://arxiv.org/abs/2604.17577`) — Corollary 3.5, Theorem 7.9 and Example 7.12. The same multinomial outcomes, but one bettor maximizes a quantile of the final wealth. No comparison with every rival on the same outcomes.
- **Stewart N. Ethier** (2004), *"The Kelly system maximizes median fortune"* (`https://doi.org/10.1239/jap/1101840570`) — Abstract; Journal of Applied Probability 41(4), 2004, Zbl 1062.60045. Maximizing the median fortune, which does not compare two fortunes on the same outcomes. Only the abstract was read.
- **Donald C. Aucamp** (1993), *"On the extensive number of plays to achieve superior performance with the geometric mean strategy"* (`https://doi.org/10.1287/mnsc.39.9.1163`) — Abstract; Management Science 39(9), 1993. How many plays the log strategy may need to outperform a significantly different one. The abstract mentions no last horizon with an undefeated bet. Only the abstract was read.
- **Spencer Congero and Kenneth Zeger** (2024), *"Competitive advantage of Huffman and Shannon-Fano codes"* (`https://doi.org/10.1109/TIT.2024.3417010`) — Corollary 2.6; IEEE Transactions on Information Theory 70(11), 2024. Prefix codes compared without a random factor, by the probability of a shorter minus that of a longer codeword. For a source drawn uniformly from the simplex, a Huffman code is optimal in this sense with a probability that tends to zero as the source grows. The introduction and the section with this corollary were read. They have no repeated bets and no last horizon.
- **Aaditya Ramdas** (2026), *"Competitive optimality in testing by betting via Bell-Cover randomization"* (`https://arxiv.org/abs/2609.35714`) — Theorem 3.5. A guarantee with probability one half for a bet multiplied by an independent uniform variable on (0,2). It gives no such conclusion with the multiplier fixed at 1.
- **Alex Garivaltis** (2019), *"Game-Theoretic Optimal Portfolios for Jump Diffusions"* (`https://doi.org/10.3390/g10010008`) — Abstract; Games 10(1), 2019. A game between two investors in continuous time, with randomized starting wealth. The abstract mentions no last horizon for bets without randomization. Only the abstract was read.
- **Yijun Zuo and Robert Serfling** (2000), *"General notions of statistical depth function"* (`https://doi.org/10.1214/aos/1016218226`) — Abstract. General properties of depth functions, which include half-space depth. The abstract has no criterion for depth one half in a multinomial law. Only the abstract was read.
- **Yijun Zuo and Robert Serfling** (2000), *"On the performance of some robust nonparametric location measures relative to a general notion of multivariate symmetry"* (`https://doi.org/10.1016/S0378-3758(99)00142-1`) — Journal of Statistical Planning and Inference 84, 2000. The source of the notion of half-space symmetry, a point of half-space depth at least one half. The text was not opened. It is cited from the account in arXiv:1604.07104.
- **Xiaohui Liu, Shihua Luo and Yijun Zuo** (2016), *"The limit of finite sample breakdown point of Tukey's halfspace median for general data"* (`https://arxiv.org/abs/1604.07104`) — Section 1. It recalls the definition of half-space symmetry, which is the condition for an undefeated bet applied to the win counts.
- **Peter J. Rousseeuw and Anja Struyf** (2004), *"Characterizing angular symmetry and regression symmetry"* (`https://doi.org/10.1016/j.jspi.2003.06.015`) — Lemma 1, Theorem 1 and Theorem 2. The half-space depth of a point is at most one half plus half the mass at the point, with equality for angular symmetry. It has no statement on multinomial laws with a growing number of trials.
- **Yijun Zuo** (2013), *"Multidimensional medians and uniqueness"* (`https://doi.org/10.1016/j.csda.2013.03.020`) — Abstract; Computational Statistics & Data Analysis 66, 2013. Uniqueness of medians defined by depth. Only the abstract was read.
- **Davy Paindaveine and Germain Van Bever** (2017), *"On the maximal halfspace depth of permutation-invariant distributions on the simplex"* (`https://arxiv.org/abs/1705.04974`) — Abstract and introduction. The largest half-space depth for a class of laws on the simplex. The laws are not multinomial counts with a growing number of trials.
- **Klaus Nehring and Clemens Puppe** (2023), *"Multi-dimensional social choice under frugal information: the Tukey median as Condorcet winner ex ante"* (`https://publikationen.bibliothek.kit.edu/1000170727`) — Section 1. A link between Tukey medians and majority comparisons in social choice. It does not treat bets or multinomial counts.
- **James K. Yarnold** (1972), *"Asymptotic Approximations for the Probability that a Sum of Lattice Random Vectors Lies in a Convex Set"* (`https://doi.org/10.1214/aoms/1177692389`) — Abstract. A lattice expansion for convex sets with an application to the multinomial chi-square statistic. The abstract has no statement on a last horizon. Only the abstract was read.
- **Sid Browne** (2000), *"Can You Do Better Than Kelly in the Short Run?"* (`https://finance.martinsewell.com/money-management/Browne2000.pdf`) — Corollary 1 and abstract. A dynamic strategy for a diffusion against one fixed benchmark by a deadline. It has no horizon law for multinomial trials.
- **Ludwig Baringhaus and Rudolf Grübel** (2022), *"The quarter median"* (`https://arxiv.org/abs/2206.11763`) — Theorem 1 and abstract. Their quarter medians are defined by the quarter spaces of an orthogonal frame, which their definition chooses together with the median. This formalization does not use quarter medians. An undefeated bet needs a condition on the half-spaces in every direction.

We found no earlier statement of the two-sided bound or of the limit constant. The comparison covers works
found in a search made in December 2026, which did not cover unindexed notes or books available only in
print. The entries say where only the abstract was read and where the text was not opened.

**Remark on the search log.** `sources/litsearch.md` is kept as it was written. Its comparison C3 says that
Proposition 1 of Tal and Tran assumes complementary win probabilities. This is a conclusion there and not an
assumption. Their Proposition 1(i), in Appendix H, is about the game with random starting sizes. It states for
the case without extinction that the two win probabilities add up to 1. The proof adds two strict
inequalities, so it needs that ties have probability zero. This holds, for example, if all returns are
positive and the starting sizes are independent and uniform. If both products of returns can be zero, a tie is
possible with random starting sizes too. In Section 2.2 they compare two strategies without random starting
sizes. For two fixed bets compared in this way ties can occur, and then the sum is below 1.

**Remark on the computations.** Section 9 of `sources/proof.md` reports finite computations with a program
that is not part of the Lean package. The program that makes the tables of the paper finds the same two
horizons, 78 for three equal horses and 133 for `p = (9,1,1)/11`. It does not repeat the comparison of one
bet with 60 random rivals. That comparison is only a sample, and no proof uses it.

## Verification

```sh
lake exe cache get
lake build HorizonLawUndefeatedHorseRaceBets Solution
lake env lean HorizonLawUndefeatedHorseRaceBets/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/horizon-law-for-undefeated-horse-race-bets

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
