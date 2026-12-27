# Target statement

## Setting and definitions

A race has m >= 3 horses. Horse i wins with probability p_i > 0, where p_1 + ... + p_m = 1, and n >= 1 races are run independently. Let N_i be the number of races won by horse i, so (N_1,...,N_m) is multinomial with parameters n and p. A fixed bettor chooses b in the closed simplex (b_i >= 0 and b_1 + ... + b_m = 1) and stakes the fraction b_i of current wealth on horse i in every race, at fixed odds o_i > 0. Starting from one unit, final wealth is W_b = product over i of (b_i o_i)^(N_i), with 0^0 = 1. The bet b is undefeated at horizon n if P(W_c > W_b) <= 1/2 for every bet c in the closed simplex, where both bettors see the same race results. Ties are not wins for c. Let N(p) be the supremum of the integers n >= 1 at which at least one undefeated bet exists, with N(p) = 0 if there is no such n. N(p) does not depend on the odds or on the order in which the horses are listed. When p is sorted in decreasing order, 1 - p_1 is the probability that the favourite loses and 1 - p_1 - p_2 is the probability that neither of the two most likely horses wins. Absolute constants are numbers that depend on neither m nor p. For q in (0,1) let D(q) be the closure in the circle R/Z of the set of classes of n q, n = 1, 2, 3, ..., and for real x let dist(x, Z) be the distance from x to the nearest integer. Define d(q) = 1/2 - min over t in D(q) of dist(t - (1 - 2q)/6, Z). Thus d(q) = 1/2 when q is irrational or q = 1/2, and d(q) >= 1/3 always. A finite check does not reach N(p) itself. Over a list of vectors p it measures the ratio (1 + H60(p))/Q(p), where Q(p) = ((1 - p_1)(1 - p_1 - p_2)^2)^(-1/3) for p sorted in decreasing order and H60(p) is the largest n <= 60 Q(p) at which at least one undefeated bet exists (0 if there is none). For a few small values of the total probability r of all but two designated horses it measures r^(2/3) times the largest n at which some bet supported on these two horses is undefeated. Both horizons are at most N(p), so before rounding the two measured numbers are lower bounds for (1 + N(p))/Q(p) and r^(2/3) N(p); equality is not claimed.

## Claim

There are absolute constants 0 < c <= C such that, for every integer m >= 3 and every probability vector p with p_1 >= p_2 >= ... >= p_m > 0, c Q(p) <= 1 + N(p) <= C Q(p), where Q(p) = ((1 - p_1)(1 - p_1 - p_2)^2)^(-1/3). Moreover the constant at an edge of the simplex is explicit: fix m >= 3 and q in (0,1), and let p^(j) be probability vectors with all entries positive in which two designated horses have probabilities (1 - r_j) q and (1 - r_j)(1 - q), and the other m - 2 horses have total probability r_j, with r_j -> 0. Then r_j^(2/3) N(p^(j)) -> (2 d(q))^(2/3) (2 pi q (1 - q))^(-1/3).

## Quantifiers, spelled out

1. (Uniform two-sided bound.) There exist real numbers 0 < c <= C such that for all integers m >= 3 and all p in R^m with p_1 >= ... >= p_m > 0 and sum p_i = 1: c Q(p) <= 1 + N(p) <= C Q(p). In particular N(p) is finite. The numbers c, C are not specified.
2. (Edge constant.) For every fixed integer m >= 3, every fixed q in (0,1), and every sequence p^(j) as described (the way the total r_j is shared among the other m - 2 horses is arbitrary and may change with j), the limit of r_j^(2/3) N(p^(j)) exists and equals (2 d(q))^(2/3) (2 pi q (1 - q))^(-1/3).

The sentences "N(p) does not depend on the odds or on the order in which the horses are listed" and "d(q) = 1/2 when q is irrational or q = 1/2, and d(q) >= 1/3 always" are part of the statement.

## Scope of the finite check mentioned in the setting

The finite check does not determine N(p). For a listed p it reports H60(p), the largest n <= 60 Q(p) at which some undefeated bet exists (bets unrestricted), or the largest n at which some bet supported on the two designated horses is undefeated. Each of these is at most N(p), and equality with N(p) is not claimed.
