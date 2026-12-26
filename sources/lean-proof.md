# How the Lean proof goes

`proof.md` is the written proof. The Lean proof has the same outline, and it proves the same two assertions without any cited hypothesis. Two arguments take another route: the upper bound for three horses (Sections 3 and 4 of `proof.md`) and the proofs by contradiction along subsequences (Sections 3 and 6). This file describes these routes. A table then goes through `proof.md` from start to end.

Theorem names are in the namespace `HorizonLawUndefeatedHorseRaceBets`, and those that begin with `Sanity.` are in the namespace `HorizonLawUndefeatedHorseRaceBets.Sanity`. The files are in the folder `HorizonLawUndefeatedHorseRaceBets`.

## Conventions

- `mass n p A` is the sum of the weights `recordProb p w` of the records `w` of `n` races that lie in `A`. For a probability vector `p` it is the probability of `A`.
- `runSum v w` is the value of the linear functional `v` at the win counts of `w`. `runSumInt l w` is the same for integer values `l`, and `runSumInt (ind j) w` is the number of wins of horse `j`.
- `IsMedianPoint n p x` is condition (H) of `proof.md` for the point `x`.
- `tri c q` is the vector `((1 - c)(1 - q), (1 - c) q, c)`, so `q` is the conditional probability of the second horse when the third one loses. `Sorted c q` says `0 < c ≤ 1/3`, `q ≤ 1/2` and `c ≤ (1 - c) q`. So the three probabilities are positive and in decreasing order. The horses are called 1, 2, 3 below, as in `proof.md`. In Lean they are `0`, `1`, `2`.
- `peak V` is `1 / √(2 π V)`, and `centre n q` is `T_n = n q - (1 - 2 q)/6`.
- `rarity p u v` is `(1 - p_u)(1 - p_u - p_v)^2`. For the two most likely horses `u` and `v` its power `-1/3` is `Q(p)`.

## One expansion for all integer functionals

`proof.md` uses an expansion of the binomial law (Lemma 4) and an expansion in the plane (formula (5)), and it sums each of them over lattice points. Lean uses a formula in one dimension that needs no such sum. Let `L` be an integer-valued linear functional of the win counts and `k` an integer. Then

  `2 π (P(L > k) - P(L < k)) = ∫ Im(E e^{i t (L - k)}) cot(t/2) dt` over `(-π, π]`,

because `∫ sin(j t) cot(t/2) dt = 2 π sign(j)` for every integer `j`. This is `sign_formula` in `Lattice.lean`, and `atom_formula` is the formula for `P(L = k)`.

`uniform_expansion` in `Edgeworth.lean` follows from the two formulas. Suppose the value of `L` in one race has mean `μ`, variance `v`, third central moment `κ`, and distance at most `B` from its mean. Put `V = n v`, and let `n ≥ 1`, `1 ≤ B`, `B² ≤ V`, `G ≥ 1`, `|n μ - k| ≤ G B` and `e ≥ 0`. Suppose the bound `TailBound` with error `e` holds for the characteristic function. Then, with an absolute constant `C`,

  `|P(L > k) - P(L < k) - 2 peak(V) (n μ - k - κ/(6 v))| ≤ C (G³ B²/V + e)` and `|P(L = k) - peak(V)| ≤ C (G³ B²/V + e)`.

For a median point `x` and the integer `k = ⌊L(x)⌋` both `P(L > k)` and `P(L < k)` are at most `1/2` (`median_val`, for the functionals `j N_2 + k N_3`). So the difference is at most `P(L = k)` in absolute value (`abs_sign_le_atom`). Each integer functional therefore gives one approximate linear equation for `x`.

## Three horses, rarest horse seldom (replaces Ranges 1 and 2)

`median_small` in `RangeSmall.lean`: for every `L > 0` there is a constant `C` such that `n q (n c)² ≤ C` whenever `n ≥ 1`, `n c ≤ L`, `Sorted c q`, and `x` is a median point for `tri c q` with `x_3 ≥ 0`. There is no limit law and no subsequence. The steps are as follows.

1. Let `g(x) = ∫ e^{-t²/2} sin(x t)/t dt` over the real line (`gaussSign`). `small_expansion` compares `2 π (P(N_2 + r N_3 > k) - P(N_2 + r N_3 < k))` with `2 E g((n q + (r - q) N_3 - k)/√W)`, where `W = n q (1 - q) ≥ 1` and `n ≥ 2`. The error is at most `24 (900 + n c)/√W` for all integers `r` and `k`.
2. A median point then gives `|E g(u (N_3 - x_3))| ≤ D/√W` for every real `u`, once `n ≥ 2` and `W` is at least a constant. The constants depend only on `L` (`mean_gaussSign_small`).
3. `gaussSign_cubic`: `|g(x) - √(2π)(x - x³/6)| ≤ C |x|⁵` for all real `x`. The values `u` and `2u` separate the first and the third moment of `N_3 - x_3` (`mean_gaussSign_expand`, `moments_of_expansion`).
4. If `W` is at least a constant that depends only on `L`, step 3 gives `|n c - x_3| ≤ 1/54`, and then the third moment about `x_3` is bounded from below. (Smaller `W` need no expansion, because `n q ≤ 2 W`.) `successMean_cube` computes `E (N_3 - a)³` for the number `N_3` of successes, and `third_moment_ge` gives `|E (N_3 - y)³| ≥ n c/9` if `0 < c ≤ 1/3`, `y = 0` when `n c < 1/6`, and `|n c - y| ≤ 1/54` when `n c ≥ 1/6`. A median point with `x_3 ≥ 0` has `x_3 = 0` when `n c < 1/6` (`median_third`).

## Three horses, rarest horse often (replaces Range 3 and Section 4)

`no_median_large` in `RangeLarge.lean`: there is an absolute `Λ > 0` such that `tri c q` has no median point if `Sorted c q`, `n ≥ 1` and `n c ≥ Λ`. `proof.md` integrates over all directions against the third harmonic. Lean uses four integer directions.

1. Fix a prime `j ≥ 500` and put `T = j √(q(1 - q)/c)` (`unitLen`). For an integer `k` that `j` does not divide, with `|k - j q| ≤ 2.1 T`, take the functional `j N_2 + k N_3`. Because `j` is a prime that does not divide `k`, the characteristic function of this functional is small away from `0` (`cos_far`, `tailBound_tri`).
2. Put `K = k - j q`. `direction_bound`: if `n c ≥ Λ_j`, a median point `x` has `|n c - x_3| ≤ 3` and `|j (n q - x_2 - q x_3) + K (n c - x_3) - κ/(6 v)| ≤ 3/2 + T/100`, where `v` and `κ` are the variance and the third central moment of the functional in one race.
3. `third_div_var`: `κ/(6 v) = (1 - 2c)/6 · K - (1 + c)/6 · ρ(K) + (1 - 2q)/6 · j χ(K)` with `ρ(K) = T² K/(K² + T²)` and `χ(K) = T²/(K² + T²)`.
4. So a function `E(K)`, the sum of a constant, a multiple of `K`, `(1 + c)/6 · ρ(K)` and a multiple of the even function `χ`, is at most `5.3 + T/100` in absolute value at `K = ±T, ±2T`. But `2 (E(T) - E(-T)) - (E(2T) - E(-2T)) = (1 + c) T/5`. Since `T ≥ 353`, this is a contradiction.

As in `proof.md`, the factor `1 + c` cannot vanish.

## The table

"Proved" means that the Lean theorem has the content of the step. "Replaced" means that Lean proves something else that is enough, and the row says what.

| Step of `proof.md` | Status | Lean |
|---|---|---|
| Section 1, Lemma 1 | proved | `undefeated_iff_isMedianPoint` (`HalfSpace.lean`), for nonnegative weights `p`, positive odds and any bet `b`, with the point `n b`. The first half is `runSum_pos_of_wins`. The second half uses `rival`, with one small parameter `e` in place of `ε` and `δ`: `isBet_rival`, `eventually_rival_wins`. |
| Section 1, example `p = (9,9,2)/20`, `n = 2` | proved | `Sanity.undefeated_zero_stake` and `Sanity.zero_stake_beaten_on_record`. |
| Section 1, a median point lies in the simplex | proved | `IsMedianPoint.mem_simplex` (`Supplement.lean`), when the weights add up to `1`. |
| Section 1, `N(p)` in terms of (H) | proved | `mem_horizons_iff` (`Supplement.lean`): for a probability vector, positive odds and `n ≥ 1`, `n` is a horizon with an undefeated bet if and only if a median point exists. |
| Section 1, odds and order play no role | proved | `horizons_comp_perm` (`Invariance.lean`), for any weights, any permutation and any two vectors of positive odds. |
| Section 1, Lemma 2 (merging) | proved | `IsMedianPoint.merge` (`HalfSpace.lean`), with the merged law from `mass_preimage` (`Records.lean`). `horizons_subset_merge` and `lastHorizon_le_merge` (`Supplement.lean`) give `N(p) ≤ N(p')` for a probability vector. The second one assumes that the horizons of the merged race are bounded, because Lean gives the value `0` to the supremum of an unbounded set. |
| Section 1, Lemma 3 for two horses | proved | `isMedianPoint_pairPoint_iff` (`Supplement.lean`), for real `k` with `0 ≤ k ≤ n`. In Lean `k` and `q` belong to the first horse named, `u`. For distinct `u` and `v`, `0 < r ≤ 1`, `0 ≤ q ≤ 1` and `n ≥ 1`, `pairPoint_integer` deduces from the two inequalities in (1) that `k` is an integer. The conditioning on `N_Z = 0` is `mass_pair` (`TwoHorses.lean`). |
| Section 1, Lemma 3 for one horse | proved | `isMedianPoint_single_iff` (`Supplement.lean`): `n` times the unit vector of `u` is a median point if and only if `p_u ^ n ≥ 1/2`. |
| Section 2, Lemma 4 | proved | `binomial_expansion` (`Binomial.lean`): both formulas for integers `k` with `|n q - k| ≤ 3` and `s² = n q (1 - q) ≥ 1`, with error at most `C/s²`. This is stronger than `o(1/s)`. The proof uses `uniform_expansion`. |
| Section 2, inside the proof of Lemma 4: expansion of `P(B = z)`, summation, midpoint rule | replaced | `uniform_expansion` (`Edgeworth.lean`), which treats the two tails at once by `sign_formula`. For `n ≥ 1` and `B |t| ≤ 1`, `StepLaw.norm_osc_sub_approx_le` (`OneRace.lean`) compares the characteristic function of `L - k` with `exp(-n v t²/2 + i ((n μ - k) t - n κ t³/6))`, a Gaussian factor with a cubic phase. The letters are those of the section on integer functionals above. |
| Section 2, formula (2) | replaced | `pair_sufficient` and `pair_necessary` (`PairCriterion.lean`), which apply `binomial_expansion` to both tails and combine it with the factor `(1 - r)^n`. |
| Section 2, statement (3) | proved | `tail_lt_half_of_far` (`Supplement.lean`), once the variance is at least an absolute constant. The main proof uses `median_near_mean` (`Binomial.lean`) instead: for a large variance a median is within `3` of the mean. |
| Section 3, Proposition 5 | proved | `sorted_bound` (`Grouping.lean`): `n³ q c² ≤ C` for `Sorted c q`, `n ≥ 1` and a median point with `x_3 ≥ 0`. Here `q = b/(1 - c) ≥ b`. The assumption `x_3 ≥ 0` always holds, by `IsMedianPoint.mem_simplex`. `horizons_cube_bound` (`UpperBound.lean`) gives the bound on the horizons and `bddAbove_of_cube` the finiteness. |
| Section 3, coordinates of a median point are medians | proved | `median_ind` (`Triple.lean`). |
| Section 3, Range 1 | replaced | `median_small`, as described above. |
| Section 3, Range 2 (Poisson and normal limits, derivatives of `H` at `0`, `E(P - l)³ = l`) | replaced | `median_small`, as described above. The third moment is that of the binomial variable, by `successMean_cube` (`BinomialMean.lean`) and `third_moment_ge` (`RangeSmall.lean`). |
| Section 4, normalisation, cumulants, inequality (4) | replaced | `stepLaw_tri` (`Triple.lean`) has the mean, the variance and the third central moment of `j N_2 + k N_3` in one race. `third_div_var` (`RangeLarge.lean`) shows the term with the factor `1 + c`. |
| Section 4, the full lattice, local expansion (5), bound (6) | replaced | `uniform_expansion` for the functionals `j N_2 + k N_3`, with `norm_charSum_tri_le` (`Triple.lean`) and `tailBound_tri` (`RangeLarge.lean`) for the characteristic function. No expansion in the plane is proved. |
| Section 4, size of `w_0` by Berry–Esseen | replaced | `median_near_mean` (`Binomial.lean`), used in `direction_bound` for `|n c - x_3| ≤ 3`. |
| Section 4, test function, (7), (8), Riemann sum, integral | replaced | `direction_bound` and `no_median_large` (`RangeLarge.lean`), as described above. |
| Section 5, greedy balancing | replaced | `exists_subset_sum` (`Grouping.lean`): if every term is at most `M ≥ 0` and the whole sum is at least `θ ≥ 0`, some subset has a sum between `θ` and `θ + M`. |
| Section 5, the three cases and the upper bound | proved | `three_bound`, `group_bound` and `median_horizon_bound` (`Grouping.lean`), with the same three cases, and then `uniform_upper` (`UpperBound.lean`). The groups differ from those of `proof.md`: each of the two or three groups that are formed has at least `1/4` of `1 - p_1` in the second case and at least `1/9` in the third. |
| Section 6, case (i) | proved | `favourite_horizon` (`LowerBound.lean`): `1/(2(1 - p_u)) ≤ 1 + N(p)` for every horse `u` with `p_u < 1`, if the set of horizons is bounded. `uniform_upper` proves that it is. |
| Section 6, phase selection | proved | `exists_good_phase` (`LowerBound.lean`): for `0 < q ≤ 1/2` and any `a` there are `n` with `a ≤ n ≤ a + 1 + 1/(4q)` and an integer `k` with `|k - T_n| ≤ 3/8`. |
| Section 6, case (ii) | proved | `two_horse_horizon` (`LowerBound.lean`): some horizon is at least `Q(p)/40` if `M (1 - p_1 - p_2) < p_2` for an absolute constant `M`. |
| Section 6, the sequence and the subsequence | replaced | `uniform_lower` (`LowerBound.lean`), a direct proof with the constant `1/(40 (M + 1))`, where `M` is the constant of case (ii). |
| Section 7, density of the orbit | proved | `mem_orbitClosure_of_irrational` (`Rotation.lean`). `proof.md` cites this fact. Lean derives the density of the forward orbit from Mathlib's theorem on the two-sided orbit and Dirichlet's approximation theorem. |
| Section 7, Lemma 6 | proved | `exists_uniform_return_gap` (`Rotation.lean`), for every real `q` and one block length for all `t` in `D(q)`. The main proof uses `exists_return_gap`, for one `t`. |
| Section 7, `D(q)` for a fraction `q` | proved | `mem_orbitClosure_rat_iff` (`Supplement.lean`): `D(q)` is the set of multiples of `1/b`, where `b` is the denominator in lowest terms. |
| Section 7, values of `d(q)` | proved | `edgeDepth_eq_half` for irrational `q` and `q = 1/2`, `third_le_edgeDepth` for `0 < q < 1`, and `edgeDepth_attained` for the minimum (`Rotation.lean`). |
| Section 7, upper bound | proved | `edge_upper` (`EdgeUpper.lean`): for fixed `q` and `e > 0`, every horizon with an undefeated bet has `r² n³ ≤ 4 d(q)²/(2 π q (1 - q)) + e` once `0 < r < s`, where `s > 0` depends only on `q` and `e`. The limit value is `K³`. The merging step is inside `group_bound`. |
| Section 7, lower bound | proved | `edge_lower` (`EdgeLower.lean`): under the same conditions some horizon with an undefeated bet on the two designated horses has `r² n³ ≥ 4 d(q)²/(2 π q (1 - q)) - e`. |
| Section 7, the limit | proved | `edge_limit` (`EdgeLimit.lean`). Finiteness of `N(p^(j))` is `horizons_bddAbove` (`EdgeTools.lean`). |
| Section 8, cited facts | replaced | The central limit theorem, Poisson convergence and the Berry–Esseen theorem are not used in Lean. The density of an irrational orbit is proved. |
| Section 9, `pair(q,r)` agrees with `N(p)` to leading order | proved | `pair_edge_limit` (`EdgeLimit.lean`): the last horizon of the bets on the two designated horses has the same limit. `pairHorizons_subset` (`TwoHorses.lean`) shows that such horizons are among all horizons. |
| Section 9, three equally likely horses: no undefeated bet on one or two horses | proved | `Sanity.not_undefeated_of_zero_stake`: a bet with a zero stake is not undefeated for any `n ≥ 1`. |
| Section 9, equal stakes at `n = 3` | proved | `uniform_three_races_le` and `uniform_three_races_eq` (`Examples.lean`): the largest probability of an open half-plane with `(1,1,1)` on its boundary is `11/27`. `Sanity.undefeated_uniform_three` proves that the bet is undefeated. |
| Section 9, `H60(p)` and `pair(q,r)` as computed values, the comparison with 60 random rivals | not formalized | These are computer runs. Neither proof uses them. |

The multinomial law of the win counts, which `target.md` states in its setting, is `winCount_multinomial` (`Main.lean`). Its proof reads the number of records with given win counts from the multinomial theorem for polynomials (`card_winCount_eq` in `Multinomial.lean`).

## Constants

The constants `c` and `C` in part 3 of `uniform_last_horizon` are not given as numbers. The Lean proof of that part takes no limit along a subsequence, but some of its constants come from existence statements, and they were not computed.
