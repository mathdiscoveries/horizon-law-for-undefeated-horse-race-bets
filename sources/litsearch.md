# Search log

> This package omits the external script described here.

Claim: How long can an undefeated bettor exist in a horse race? A uniform horizon law with an explicit edge constant
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T22:56:09Z | arxiv |  |  | all:"horse race" AND all:"competitive optimality" | 0 | 0 | records/20261223T225609Z-arxiv-all-horse-race-and-all-competitive-optim.json |
| 2026-12-23T22:56:20Z | hexagon |  |  | horse race betting Kelly competitive optimality probability outperform | 0 | 0 | records/20261223T225620Z-hexagon-horse-race-betting-kelly-competitive-opt.json |
| 2026-12-23T22:56:32Z | datacite |  |  | Cover AND (conjecture OR Kelly OR horse-race) | 5018 | 10 | records/20261223T225632Z-datacite-cover-and-conjecture-or-kelly-or-horse-r.json |
| 2026-12-23T22:56:35Z | oeis |  |  | multinomial median | 1 | 1 | records/20261223T225635Z-oeis-multinomial-median.json |
| 2026-12-23T22:56:37Z | scholar |  | novelty | "multinomial distribution" "halfspace depth" Tukey median halfspace symmetry |  | 7 | records/20261223T225637Z-scholar-multinomial-distribution-halfspace-depth.json |
| 2026-12-23T22:56:39Z | core |  | novelty | abstract:(Condorcet AND winner) likelihood majority probabilistic forecasts | 0 | 0 | records/20261223T225639Z-core-condorcet-winner-likelihood-majority-pro.json |
| 2026-12-23T22:56:50Z | hexagon |  |  | "uniform trinomial" halfspace depth median | 0 | 0 | records/20261223T225650Z-hexagon-uniform-trinomial-halfspace-depth-median.json |
| 2026-12-23T22:56:53Z | hexagon |  |  | "symmetric trinomial" Tukey median halfspace symmetry | 0 | 0 | records/20261223T225653Z-hexagon-symmetric-trinomial-tukey-median-halfspa.json |
| 2026-12-23T22:57:03Z | hexagon |  |  | "three horses" Kelly betting probability outperform competitive optimality | 0 | 0 | records/20261223T225703Z-hexagon-three-horses-kelly-betting-probability-o.json |
| 2026-12-23T22:58:11Z | arxiv |  |  | all:"trinomial distribution" AND (all:"median" OR all:"depth") | 0 | 0 | records/20261223T225811Z-arxiv-all-trinomial-distribution-and-all-media.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | web | https://isl.stanford.edu/~cover/papers/paper48.pdf | Bell and Cover, Competitive optimality of logarithmic investment, Math. Oper. Res. 5(2), 1980, Zbl 0442.90120 | relative | Theorem 1 and Corollary 2, p. 164 — Dropping the randomization U increases this probability by at most a factor of 2. |
| C2 | web | https://isl.stanford.edu/~cover/papers/paper84.pdf | Bell and Cover, Game-theoretic optimal portfolios, Management Science 34(6), 1988, Zbl 0649.90014 | relative | Theorems 1 and 4 and conclusion, p. 733 — the same sequential portfolio selections, followed now by appropriate fair randomization, is minimax. |
| C3 | web | https://arxiv.org/pdf/2003.06793 | Adaptive Bet-Hedging Revisited: Considerations of Risk and Time Horizon, arXiv:2003.06793 | relative | Appendix G and Proposition 3 — Here we assume lineage size initial randomization |
| C4 | web | https://arxiv.org/pdf/2604.17577 | Exact Finite-Horizon Quantile Kelly for Repeated Multi-Outcome Events, arXiv:2604.17577 | relative | Corollary 3.5, Theorem 7.9 and Example 7.12 — the upper median of terminal wealth is a piecewise monomial function |
| C5 | web | https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/kelly-system-maximizes-median-fortune/DD46B2432B0E251CF2CFFA9E90D31A2B | Ethier, The Kelly system maximizes median fortune, J. Appl. Probab. 41(4), 2004, Zbl 1062.60045 | relative | abstract only — Less well known is the fact that it maximizes the median of the gambler's fortune. |
| C6 | web | https://arxiv.org/pdf/2609.35714 | Competitive optimality in testing by betting via Bell-Cover randomization, arXiv:2609.35714 | relative | Theorem 3.5 — 𝑈 ∼ Unif(0, 2) independently of the data and the opponent’s seed |
| C7 | web | https://api.openaire.eu/search/publications?doi=10.1214%2Faos%2F1016218226&format=json | Zuo and Serfling, General notions of statistical depth function, 2000 | relative | abstract only — affine invariance, maximality at center, monotonicity relative to deepest point, and vanishing at infinity. |
| C8 | web | https://api.openaire.eu/search/publications?doi=10.1214%2Faoms%2F1177692389&format=json | Yarnold, Asymptotic Approximations for the Probability that a Sum of Lattice Random Vectors Lies in a Convex Set, 1972, doi:10.1214/aoms/1177692389 | relative | abstract only — In this paper, Ranga Rao's expansion is used to obtain a different expansion, when $B$ is convex. |
| C9 | web | https://finance.martinsewell.com/money-management/Browne2000.pdf | Can You Do Better Than Kelly in the Short Run?, https://finance.martinsewell.com/money-management/Browne2000.pdf | relative | Corollary 1 and abstract — dynamic state and time dependent policy |
| C10 | scholar | https://arxiv.org/pdf/2206.11763 | The quarter median | relative | Theorem 1 and abstract — pairwise intersections of the half-spaces associated with the coordinate hyperplanes of an orthogonal basis |

## Unavailable

## Not searched
- Unindexed seminar notes and print-only books were outside this search. Only the first ten DataCite records were returned. C5, C7 and C8 were compared at abstract level.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Robust statistics (search lead). For n iid categorical observations with sorted positive masses p on m≥3 categories, seek a point b of the closed simplex of Tukey depth at least 1/2 for the empirical proportions (all closed halfspaces through b). The proposed link uses log likelihood comparisons and local directions. Support faces require separate care because zero likelihood ties count for neither side. Search for the last sample size admitting this depth.

B. Social choice. Multinomial histograms with n trials and probabilities p as above are voters of weight equal to their probability. Alternatives are all simplex forecasts, ranked by product likelihood with zero exponents ignored. Seek the last electorate parameter admitting a weak Condorcet winner under strict majority of total weight, including abstentions in the denominator. Common odds cancel.

For both, last means supremum over positive integers with empty value zero. One plus this index should be within universal factors of [(1-p1)(1-p1-p2)^2]^(-1/3). At fixed m and fixed conditional binary split q in (0,1), arbitrary positive residual masses totaling r→0, the index times r^(2/3) should tend to (2d)^(2/3)/(2πq(1-q))^(1/3), d = 1/2 minus the circle distance from (1-2q)/6 to the closed positive orbit of q.

- A used Scholar with `"multinomial distribution" "halfspace depth" Tukey median halfspace symmetry`. Seven returns included C10, which equips one orthogonal frame with median constraints. No result gave the last sample size for all directions.
- B used CORE with `"Condorcet winner" likelihood majority probabilistic forecasts`, sent as `abstract:(Condorcet AND winner) likelihood majority probabilistic forecasts`, zero returns. Web follow-up on `"Condorcet winner" betting probability beating Kelly portfolios majority rule` found generic voting rules.
- Further web queries included `"probability" "competitive optimality" Kelly nonrandomized portfolios beating log optimal strategy finite games`, `"multinomial distribution" "Tukey median" halfspace depth exact symmetry counts`, `"uniform trinomial" Tukey median halfspace depth`, `"symmetric trinomial" halfspace depth median multinomial` and `"three horses" Kelly "probability of beating" betting strategy game`. These led to portfolio comparisons, depth definitions and unrelated trinomial pricing models. No exact last horizon surfaced.
- C5 uses the journal abstract in the captured Cambridge HTML. C7 and C8 each had one matching OpenAIRE result and a single original article description with matching title, authors, DOI and Project Euclid OAI identifier. C7 is in JATS prose, C8 gives the paper's own expansion and numerical study. Neither description is labeled as a zbMATH contribution. Direct Euclid pages did not supply readable text here.

## Statement comparisons

- C1 — Bell and Cover multiply the log optimum by independent uniform capital. The unrandomized bound 1/c at wealth multiple c gives only 1 at equality of scale, insufficient for the strict majority test.
- C2 — Bell and Cover permit sequential portfolios and fair randomization for general nondecreasing ratio payoffs. The strict win step is discontinuous at one and fails the derivative condition in their pure strategy theorem.
- C3 — Tal and Tran compare shared environments, but their finite game uses two environments and randomized starting sizes. Proposition 1 assumes complementary win probabilities without extinction, which deterministic stakes with ties need not satisfy.
- C4 — Long treats the same multinomial monomials and support faces. The ternary example uses (0.6,0.3,0.1) at n=2. Maximizing a marginal quantile gives no simultaneous bound on paired strict wins against every competitor.
- C5 — Ethier (abstract only) describes maximizing median fortune, which by itself does not compare two fortunes on the same outcomes or determine their last majority-stable horizon.
- C6 — Ramdas obtains a half-probability guarantee for a numeraire e-variable multiplied by an independent uniform draw on (0,2). The theorem gives no such conclusion with the multiplier fixed at one.
- C7 — Zuo and Serfling (abstract only) study general properties of depth functions, with no stated criterion for attaining depth one half in a multinomial law as the trial count varies.
- C8 — Yarnold (abstract only) describes a lattice expansion for convex sets and a multinomial chi-square application. The stated approximation supplies neither a dimension-uniform last majority horizon nor a limit under vanishing cell probabilities.
- C9 — Browne optimizes a dynamic diffusion strategy against a specified constant proportion benchmark by a deadline. This does not establish existence against all fixed challengers for multinomial trials.
- C10 — Baringhaus and Grübel obtain quarter medians in a selected orthogonal frame. Their existence theorem does not impose the half-mass condition simultaneously in every direction.

## Special cases

- uniform trinomial — For three equal masses the claim bounds 1+N up to universal factors with Q=(27/2)^(1/3). Hexagon and web searches found no exact last horizon for fixed bets counting strict wins only.
- symmetric trinomial — For ((1-r)/2,(1-r)/2,r) with r positive tending to zero, q=1/2 gives the predicted scaled limit (2/π)^(1/3). Hexagon, arXiv and web searches found no exact result for the paired majority test in this family. The binary endpoint is excluded.
