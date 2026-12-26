# Proof

> This package omits the external script described here.

Notation. N = (N_1,...,N_m) is the vector of win counts, x denotes a point of R^m, and C, C', ... are absolute constants (independent of m, p, n) that may change from line to line. "Triple" means a probability vector (a,b,c) with a >= b >= c > 0. Then a >= 1/3, b <= 1/2, c <= 1/3. phi(w) = (2 pi)^(-1) exp(-|w|^2/2) on R^2, Phi is the standard normal distribution function, and Q(p) = ((1-p_1)(1-p_1-p_2)^2)^(-1/3) for sorted p. Note Q(p) >= 1.

## 1. Undefeated bets are half-space medians

**Lemma 1.** Fix n >= 1 and b in the closed simplex, and put x = nb. Then b is undefeated at horizon n if and only if

  (H)  P(v.(N - x) > 0) <= 1/2 for every v in R^m.

*Proof.* Since the coordinates of N sum to n, v.(N - x) = (v - (v.b)1).N, so (H) is equivalent to: P(v.N > 0) <= 1/2 for every v with v.b = 0. Let S = {i : b_i > 0}, Z its complement, N_Z the total count on Z.

(H) implies undefeated. Let c be any bet and c(S) the sum of c_i over S. Put v_i = c_i/b_i - c(S) for i in S and v_i = M for i in Z, with M > n max_S |v_i|. Then v.b = c(S) - c(S) = 0. If N_Z > 0 then v.N >= M - n max_S |v_i| > 0. Now let N_Z = 0 and W_c > W_b. Then W_b > 0, because only horses in S have won, and so W_c > 0. Let S_+ = {i in S : N_i > 0}; it is not empty since n >= 1. From W_c > 0 we get c_i > 0 for every i in S_+ (for i in S with N_i = 0 the stake c_i may be 0; then the factor 0^0 = 1 is present in W_c and no logarithm of c_i is taken). By the convention 0^0 = 1 the horses outside S_+ contribute the factor 1 to both W_b and W_c, and the odds cancel in the ratio, so
 0 < log(W_c/W_b) = sum_{S_+} N_i log(c_i/b_i) <= sum_{S_+} N_i (c_i/b_i - 1),
by log t <= t - 1 for t > 0, applied only at i in S_+. For i in S outside S_+ the term N_i (c_i/b_i - 1) is a well-defined real number equal to 0 (b_i > 0 and N_i = 0), so these terms may be restored in the linear sum: sum_S N_i (c_i/b_i - 1) > 0. As sum_S N_i = n and c(S) <= 1,
 v.N = sum_S N_i c_i/b_i - n c(S) >= sum_S N_i c_i/b_i - n = sum_S N_i (c_i/b_i - 1) > 0.
So {W_c > W_b} is contained in {v.N > 0}, which has probability at most 1/2.

Undefeated implies (H). Let v.b = 0. For small eps, delta > 0 let c_i = (1-delta) b_i (1 + eps v_i) on S and c_i = delta/|Z| on Z (if Z is empty take delta = 0). Since sum_S b_i v_i = 0 this is a bet. If N_Z > 0 then W_b = 0 < W_c. If N_Z = 0 and v.N > 0, then all c_i with i in S are positive, log(W_c/W_b) = n log(1-delta) + sum_S N_i log(1 + eps v_i), and sum_S N_i log(1+eps v_i) = eps v.N + O(eps^2) > 0 for eps small; then take delta small. There are finitely many values of N, so one choice of (eps, delta) works for all of them, and {v.N > 0} is contained in {W_c > W_b}. Hence P(v.N > 0) <= 1/2. QED

Example (zero stakes and zero counts together). For p = (9,9,2)/20, n = 2 the bet b = (1/2,1/2,0) satisfies (H), and c = (1,0,0) beats it on the outcome (2,0,0), where c_2 = N_2 = 0 < b_2. Here S_+ = {1}, the logarithmic inequality reads 2 log 2 <= 2, and the restored term is N_2 (c_2/b_2 - 1) = 0.

A point x satisfying (H) automatically lies in the simplex {x_i >= 0, sum x_i = n}: otherwise a hyperplane strictly separates x from the support of N, and some open half-space through x has probability 1. So N(p) is the supremum of the n at which (H) has a solution x with sum x_i = n. The odds and the order of the horses play no role. In what follows x "is a median point" if (H) holds.

**Lemma 2 (merging).** Let p' be obtained from p by adding up the probabilities in the blocks of a partition of the horses. Then N(p) <= N(p').

*Proof.* Let A add up coordinates over blocks. If x is a median point for N, then for every u, u.(AN - Ax) = (A^T u).(N - x), so Ax is a median point for AN, which is multinomial(n, p'). Zero coordinates of x need no separate treatment. QED

**Lemma 3 (no stake on Z).** Let S consist of two horses with total probability 1 - r, r > 0, and let q be the conditional probability of the second one given S. Let B be Bin(n,q). The point x with coordinates n-k and k on S (k real, 0 <= k <= n) and 0 elsewhere is a median point if and only if

  (1-r)^n P(B <= k) >= 1/2 and (1-r)^n P(B >= k) >= 1/2,     (1)

and then k is an integer. If S is a single horse of probability 1 - e, then n times its unit vector is a median point if and only if (1-e)^n >= 1/2.

*Proof.* On N_Z = 0 we have v.(N - x) = (v_2 - v_1)(N_2 - k), and N_2 is then distributed as B. The maximum over v of P(v.(N-x) > 0) is attained with v_i very large on Z, and equals P(N_Z > 0) + P(N_Z = 0) max(P(B > k), P(B < k)). With P(N_Z = 0) = (1-r)^n this is at most 1/2 exactly when (1) holds. Adding the two inequalities in (1) gives (1-r)^n (1 + P(B = k)) >= 1, so P(B = k) > 0 and k is an integer. The one-horse case is the same without the second term. QED

## 2. A uniform expansion for the binomial law

**Lemma 4.** Let B be Bin(n,q), 0 < q < 1, s^2 = n q (1-q). As s -> infinity, uniformly over all (n,q) with the given s and all integers k with |k - nq| <= 2,

  P(B <= k) = 1/2 + (2 pi)^(-1/2) s^(-1) (k - nq + 1/2 + (1-2q)/6) + o(1/s),
  P(B >= k) = 1/2 + (2 pi)^(-1/2) s^(-1) (nq - k + 1/2 - (1-2q)/6) + o(1/s).

*Proof.* Let f(t) be the characteristic function of one centred Bernoulli variable. |f(t)|^2 = 1 - 2q(1-q)(1 - cos t), so |f(t)|^n <= exp(-2 s^2 t^2/pi^2) for |t| <= pi. Put t = u/s. The centred summand divided by s is bounded by 1/s, has variance 1/n, third moment of absolute value at most 1/(ns), and fourth moment at most 1/(n s^2). For |u| <= s^(1/4), Taylor expansion of n log f gives n log f(u/s) = -u^2/2 - i g u^3/6 + O(u^4/s^2), g = (1-2q)/s (the error includes the term n (u^2/n)^2 = u^4/n <= u^4/s^2). Hence f(u/s)^n = e^{-u^2/2}(1 - i g u^3/6 + O((u^4 + u^6)/s^2)) there, and outside that range the Gaussian bound makes the contribution to the inversion integral O(s^(-2)). Fourier inversion gives, uniformly in integers z, with w_z = (z - nq)/s,

  P(B = z) = s^(-1) [h_1(w_z) + O(s^(-2))],  h_1(w) = (2 pi)^(-1/2) e^{-w^2/2} (1 + g (w^3 - 3w)/6).

Sum over z <= k with |w_z| <= L = s^(1/2). The errors add up to O(L s^(-2)) = O(s^(-3/2)), and the rest has probability at most E|(B-nq)/s|^4 / L^4 = O(s^(-2)), the fourth moment being at most 3 + 1/s^2. The midpoint rule for h_1 with step 1/s has error O(s^(-2)). So P(B <= k) = int_{-infinity}^y h_1 + O(s^(-3/2)), y = (k + 1/2 - nq)/s. The integral is Phi(y) - g (y^2 - 1)(2 pi)^(-1/2)e^{-y^2/2}/6, and since y = O(1/s) and g = O(1/s) it equals 1/2 + (2 pi)^(-1/2)(y + g/6) + O(s^(-2)). This is the first formula. The second is the first applied to n - B, with q, k replaced by 1-q, n-k. QED

Consequently, writing T_n = nq - (1-2q)/6,

  min(P(B <= k), P(B >= k)) = 1/2 + (2 pi)^(-1/2) s^(-1) (1/2 - |k - T_n|) + o(1/s)  for |k - nq| <= 2.     (2)

If k is an integer with |k - nq| > 1, then the smaller of the two probabilities is less than 1/2 once s is large. Indeed if k < nq - 1, let k' be the integer in (nq - 2, nq - 1]; then P(B <= k) <= P(B <= k') <= 1/2 + (2 pi)^(-1/2)s^(-1)(-1 + 1/2 + 1/6) + o(1/s) < 1/2. The case k > nq + 1 is symmetric.     (3)

## 3. Upper bound for three horses

**Proposition 5.** There is an absolute constant C_0 such that for every triple (a,b,c) and every n at which a median point exists, n^3 b c^2 <= C_0. Hence N(a,b,c) <= C_0^(1/3) (b c^2)^(-1/3) < infinity.

*Proof.* Suppose not. Then there are triples (a_j,b_j,c_j) and n_j with median points x^(j) such that, with mu = nb and lambda = nc (index j suppressed), mu lambda^2 -> infinity. Pass to a subsequence along which lambda converges in [0, infinity]. Since lambda <= mu, we have mu -> infinity in all cases. Write q = b/(1-c). As b <= a, q <= 1/2, and q >= b. We write N = (N_1,N_2,N_3), so N_3 is Bin(n,c), and given N_3 = i, N_2 is Bin(n-i,q). The coordinates of a median point are medians of the coordinates of N (take v = +- a unit vector in (H)).

**Range 1: lambda -> 0.** P(N_3 = 0) -> 1, so eventually the median x_3 is 0. By Lemma 3 (whose hypotheses hold with S = the first two horses), x_2 = k is an integer and, adding the two inequalities in (H) for the events {N_3 > 0 or N_2 > k} and {N_3 > 0 or N_2 < k} (these are v.(N - x) > 0 for v = (0,1,M) and v = (0,-1,M) with M > n),
 1 + P(N_3 > 0) - P(N_3 = 0, N_2 = k) <= 1, so P(N_3 > 0) <= P(N_2 = k).
The left side is 1 - (1-c)^n >= 1 - e^(-lambda) >= lambda/2 for lambda <= 1. The right side is at most (2 pi)^(-1) int_{-pi}^{pi} exp(-n b(1-b)(1 - cos t)) dt <= C mu^(-1/2), as b <= 1/2. So lambda mu^(1/2) <= 2C, contradicting mu lambda^2 -> infinity.

**Range 2: lambda -> l in (0, infinity).** Then n >= mu -> infinity and c -> 0, so N_3 converges in law to a Poisson(l) variable P. Let s^2 = nq(1-q) >= mu/2 -> infinity. For each fixed i, given N_3 = i, (N_2 - nq)/s converges in law to a standard normal, because its mean -iq/s tends to 0 and its variance to 1. So ((N_2 - nq)/s, N_3) converges in law to (G, P) with G standard normal independent of P. The medians x_3 and y = (x_2 - nq)/s stay bounded; pass to a subsequence with x_3 -> t and y -> y_0. For each real u, (H) with v = +-(0, 1/s, u) says that (N_2 - x_2)/s + u(N_3 - x_3) is positive, and negative, with probability at most 1/2. The limit G - y_0 + u(P - t) has a continuous distribution, so it is positive with probability exactly 1/2:
 E Phi(u(P - t) - y_0) = 1/2 for every real u.
u = 0 gives y_0 = 0. So H(u) = E[2 Phi(u(P-t)) - 1] vanishes identically. All derivatives of Phi are bounded and P has all moments, so we may differentiate under the expectation at u = 0: H'(0) = 2(2 pi)^(-1/2) E(P - t) = 0 and H'''(0) = -2(2 pi)^(-1/2) E(P - t)^3 = 0. The first gives t = l, and then E(P - l)^3 = l > 0 contradicts the second.

**Range 3: lambda -> infinity.** This is Section 4, where a contradiction is derived. QED

## 4. Range 3: the third angular harmonic

Assume lambda -> infinity, with lambda <= mu, and let x be a median point.

**Normalisation.** Put s^2 = n(1-c)q(1-q) = mu(1-q) >= mu/2 and
 U = (N_3 - nc)/(nc(1-c))^(1/2),  V = (N_2 - (n - N_3)q)/s,  W = (U,V).
W is a sum of n i.i.d. centred vectors xi. The U-part of xi is (1-c)/(nc(1-c))^(1/2) if horse 3 wins and -c/(nc(1-c))^(1/2) otherwise. The V-part is 0, (1-q)/s, -q/s if horse 3, 2, 1 wins. Hence:

* U and V are uncorrelated with variance 1 (given that horse 3 loses, the U-part is constant and the V-part has mean 0);
* |xi| <= H := 2 lambda^(-1/2), because |U-part|^2 <= 1/(lambda(1-c)) <= 1.5/lambda and |V-part|^2 <= 1/(mu(1-q)) <= 2/lambda;
* the third cumulants of W are
 k_UUU = (1-2c)/(nc(1-c))^(1/2), k_UVV = -c/(nc(1-c))^(1/2), k_UUV = 0 (the U-part is constant and the V-part has mean 0 given that horse 3 loses, and the V-part is 0 otherwise), and |k_VVV| <= H;
* E|W|^4 <= C.

In particular k_UUU - 3 k_UVV = (1+c)/(nc(1-c))^(1/2) >= lambda^(-1/2).     (4)

*The full lattice.* For z = (z_2,z_3) in R^2 put
 w_z = ( (z_3 - nc)/(nc(1-c))^(1/2), (z_2 - (n - z_3)q)/s ).
This is an invertible affine map of the plane, and W = w_(N_2,N_3). Let Lam = {w_z : z in Z^2} be the image of ALL integer pairs. Lam is a translate of a lattice in R^2. The law of W is carried by the finite subset of Lam that comes from the count triangle Tri = {z in Z^2 : z_2 >= 0, z_3 >= 0, z_2 + z_3 <= n}; this finite subset is not a lattice and its cells do not cover the plane. We therefore always work on the full Lam and extend the mass function by zero:
 P(z) := P((N_2,N_3) = z) for z in Z^2, so P(z) = 0 for z outside Tri.
All sums over z below run over z in Z^2, subject only to the conditions displayed, and E g(W) = sum_{z in Z^2} P(z) g(w_z) for every function g.

The linear part A of z -> w_z satisfies A Cov(N_2,N_3) A^T = Cov(W) = I, so |det A| = 1/D, where D^2 = det Cov(N_2,N_3) = n^2 abc >= lambda mu/3. The unit steps in z_2 and z_3 are mapped to (0, 1/s) and ((nc(1-c))^(-1/2), q/s). The parallelogram spanned by these two vectors has area 1/D and diameter at most rho = C lambda^(-1/2), and its translates centred at the points of Lam tile the whole plane.

**Local expansion.** Let kappa(w) denote the cubic form of the third cumulants and He the corresponding Hermite polynomial, kappa:He(u,v) = k_UUU(u^3-3u) + 3k_UUV(u^2-1)v + 3k_UVV u(v^2-1) + k_VVV(v^3-3v). Uniformly over ALL integer pairs z in Z^2, inside or outside Tri,

  P(z) = D^(-1)[h(w_z) + O(1/lambda)],  h = phi (1 + kappa:He/6).     (5)

(For z outside Tri the left side is 0 and (5) says that h(w_z) = O(1/lambda).)

*Proof of (5).* Let f(t), t = (t_2,t_3) in [-pi,pi]^2, be the characteristic function of the one-race vector of (N_2,N_3). Then |f(t)|^2 = 1 - 2[ab(1-cos t_2) + ac(1 - cos t_3) + bc(1 - cos(t_2-t_3))], so with a >= 1/3 and 1 - cos t >= 2t^2/pi^2,
 |f(t)|^n <= exp(-(2/(3 pi^2))(mu t_2^2 + lambda t_3^2)).
Let tau be the variable dual to W, so that t.(N - EN) = tau.W and |tau|^2 = Var(t.N) = n[ab t_2^2 + ac t_3^2 + bc(t_2-t_3)^2]. This lies between (1/3)(mu t_2^2 + lambda t_3^2) and 2(mu t_2^2 + lambda t_3^2) (use (t_2-t_3)^2 <= 2t_2^2 + 2t_3^2, a + 2c <= 2, a + 2b <= 2). So |f|^n <= exp(-|tau|^2/(3 pi^2)) on the whole square, and the image of the square contains the ball |tau| <= lambda^(1/8) when lambda is large. For |tau| <= lambda^(1/8) the variable X = tau.xi satisfies |X| <= H|tau| -> 0, E X^2 = |tau|^2/n, |E X^3| <= H|tau|^3/n, E X^4 <= H^2|tau|^4/n, so
 n log E e^{iX} = -|tau|^2/2 - i kappa(tau)/6 + O(|tau|^4/lambda),  |kappa(tau)| <= H|tau|^3,
(the quadratic term of the logarithm contributes O(|tau|^4/n) = O(|tau|^4/lambda)), and the last two terms are bounded. Therefore E e^{i tau.W} = e^{-|tau|^2/2}(1 - i kappa(tau)/6 + O((|tau|^4+|tau|^6)/lambda)) there. Outside that ball both E e^{i tau.W} (on the image of the square) and e^{-|tau|^2/2}(1 + |kappa(tau)|) integrate to O(exp(-c lambda^(1/4))). The inversion formula
 P(z) = (2 pi)^(-2) int_{[-pi,pi]^2} E e^{i t.((N_2,N_3) - z)} dt
holds for every z in Z^2, because the integral of e^{i t.(y - z)} over the square is (2 pi)^2 if y = z and 0 if y is another integer pair; for z outside Tri both sides are 0. Here t.((N_2,N_3) - z) = tau.(W - w_z). With dt = D^(-1) dtau this gives (5) for every z in Z^2, with an error bound that does not depend on z, since h is the inverse transform of e^{-|tau|^2/2}(1 - i kappa(tau)/6). QED

By (5), max over z in Z^2 of P(z) <= C/D <= C'(lambda mu)^(-1/2).     (6)

**The test function.** Let w_0 be the value of W at x (use the same affine formulas). Applying (H) to the linear functionals U and V, and the Berry-Esseen theorem for U and V (sums of n i.i.d. terms bounded by H, total variance 1), gives |w_0| <= C lambda^(-1/2). For w = R(cos th, sin th), R > 0, let psi(w) = cos 3th, and psi(0) = 0. The Fourier series of the square wave, sign(cos beta) = (4/pi) sum_k (-1)^k cos((2k+1)beta)/(2k+1), gives for w not 0
 psi(w) = -(3/4) int_0^{2pi} sign(v_alpha . w) cos(3 alpha) d alpha,  v_alpha = (cos alpha, sin alpha).
By (H), P(v_alpha.(W-w_0) > 0) and P(v_alpha.(W-w_0) < 0) are at most 1/2 each, so their difference is at most P(v_alpha.(W-w_0) = 0) in absolute value, and for all but countably many alpha the latter is P(W = w_0) = P(N = x) (which is 0 if x is not an integer point). Since int |cos 3 alpha| d alpha = 4, using (6),

  |E psi(W - w_0)| <= 3 P(N = x) <= C (lambda mu)^(-1/2) = o(lambda^(-1/2)).     (7)

**Evaluation of the same expectation.** We show

  E psi(W - w_0) = (1/16)(pi/2)^(1/2) (1+c)/(nc(1-c))^(1/2) + o(lambda^(-1/2)).     (8)

(a) Reduction to a Riemann sum. Let L = lambda^(1/6). P(|W| > L) <= C L^(-4) = O(lambda^(-2/3)). The cells centred at the points of Lam with |w_z| <= L are disjoint up to boundaries, have area 1/D and lie in the disc of radius L + rho, so there are at most C D L^2 integer pairs z with |w_z| <= L. For each of them, whether or not z lies in Tri, (5) applies, and the errors in (5) contribute O(L^2/lambda) = O(lambda^(-2/3)) in total. The sum of D^(-1)|h(w_z)| over all z in Z^2 with |w_z| > L is smaller than any power of 1/lambda (compare it with an integral, cell by cell). So
 E psi(W - w_0) = sum_{z in Z^2} P(z) psi(w_z - w_0) = D^(-1) sum_{z in Z^2} F(w_z - w_0) + O(lambda^(-2/3)),  F(y) = psi(y)h(y + w_0).
The last sum is over the full lattice, including the pairs outside Tri.

(b) Riemann sum to integral. Centre a cell (parallelogram of area 1/D, diameter at most rho) at each point y = w_z - w_0, z in Z^2. These cells tile the plane, so int F over R^2 is the sum of the integrals of F over them; this would be false for the cells of the points of Tri alone. psi is smooth away from 0 and homogeneous of degree 0, so |grad^2 F(y)| <= C(1 + |y|^(-2)) e^{-|y|^2/8}. For a cell centred at y with |y| >= 2 rho, central symmetry kills the linear term and the error is at most rho^2 D^(-1) sup_cell |grad^2 F|; these add up to at most C rho^2 int_{|y| >= rho} (1 + |y|^(-2)) e^{-|y|^2/32} dy = O(lambda^(-1) log lambda). The cells with |y| < 2 rho have total area O(rho^2) = O(1/lambda), and F is bounded. So D^(-1) sum_{z in Z^2} F(w_z - w_0) = int_{R^2} F + O(lambda^(-1) log lambda).

(c) The integral. int psi(w) phi(w + w_0) dw is a smooth odd function of w_0 (replace w by -w), whose linear part is -int psi(w)(w.w_0) phi(w) dw = 0, because cos 3th is orthogonal to cos th and sin th. So it is O(|w_0|^3) = O(lambda^(-3/2)). Replacing w + w_0 by w in the correction phi kappa:He/6 costs O(lambda^(-1/2)|w_0|) = O(1/lambda). It remains to compute int psi phi kappa:He/6. The terms of He of degree 1 are orthogonal to psi. Of the cubic terms, u^3 has cos 3th component R^3/4, u v^2 has -R^3/4, and u^2 v, v^3 contain only sines. With mean of cos^2(3th) equal to 1/2 and E R^3 = int_0^infinity r^4 e^{-r^2/2} dr = 3(pi/2)^(1/2),
 int psi phi kappa:He/6 = (1/6)(1/2)(1/4)(k_UUU - 3k_UVV) 3(pi/2)^(1/2) = (1/16)(pi/2)^(1/2)(1+c)/(nc(1-c))^(1/2)
by (4). This proves (8).

By (4) the main term of (8) is at least (1/16)(pi/2)^(1/2) lambda^(-1/2), which contradicts (7) for large lambda. This finishes Range 3 and Proposition 5. QED

Remark. The first harmonic would only locate w_0. The third harmonic does not see w_0 to first order, and in it the skewness of the rarest coordinate cannot be cancelled by the other cumulants: k_UUU > 0 and -3k_UVV > 0 have the same sign, uniformly in q.

## 5. Upper bound for all m

Let m >= 3, p sorted, e = 1 - p_1, r = 1 - p_1 - p_2. Note r > 0. For a triple (a,b,c), b + c <= 2b, so (b c^2)^(-1/3) <= 2^(1/3) Q(a,b,c), and Proposition 5 gives 1 + N(a,b,c) <= C Q(a,b,c). By Lemma 2 it is enough to merge p into a triple T with Q(T) <= C Q(p).

We use greedy balancing: put items in decreasing order one at a time into the currently lightest of g groups. The final group totals then differ by at most the largest item.

* If r <= p_2: T = (p_1, p_2, r). It is sorted and Q(T) = Q(p).
* If r > p_2 and p_1 >= 1/3: split {2,...,m} into two groups by greedy balancing. They differ by at most p_2, so each has total at least (e - p_2)/2 = r/2. In the triple T formed by p_1 and the two groups, the smallest entry is at least min(1/3, r/2) >= r/3. Each entry is at most max(p_1, 1 - p_1), so one minus the largest entry is at least min(e, 1/3) >= e/3. So Q(T) <= 3 Q(p).
* If p_1 < 1/3: split all horses into three groups by greedy balancing. Totals differ by at most 1/3, so the smallest total A satisfies 1 <= 3A + 2/3, A >= 1/9. Then Q(T) <= ((2/9)(1/81))^(-1/3) < 8 <= 8 Q(p).

Hence 1 + N(p) <= C Q(p) for all m and p.

## 6. Lower bound for all m

Suppose there is no c > 0 with 1 + N(p) >= c Q(p). Then there is a sequence of vectors p (index suppressed) with (1 + N(p))/Q(p) -> 0; so Q(p) -> infinity, i.e. e r^2 -> 0, and since r <= e, r -> 0. Pass to a subsequence along which p_2/r converges in [0, infinity].

**(i) p_2/r bounded by M.** Then e = p_2 + r <= (M+1) r -> 0 and Q(p) <= (M+1)^(2/3)/e. By Lemma 3 staking everything on the favourite is undefeated when (1-e)^n >= 1/2, i.e. for n = floor(log 2/(-log(1-e))), which is at least 1/(2e) for small e. So (1 + N(p))/Q(p) >= (1/2)(M+1)^(-2/3), a contradiction.

**(ii) p_2/r -> infinity.** Let S be the two most likely horses and q = p_2/(p_1+p_2) = p_2/(1-r) <= 1/2. Then q/r -> infinity and e = p_2 + r, so Q(p) = (1 + o(1))(q r^2)^(-1/3). Fix a small eta > 0 and let n_0 = ceil(eta (q r^2)^(-1/3)). Then n_0 q >= eta (q/r)^(2/3) -> infinity.

*Phase selection.* Among n_0, n_0 + 1, ..., n_0 + ceil(1/(4q)) there is an n with dist(T_n, Z) <= 3/8, T_n = nq - (1-2q)/6. If n_0 does not qualify, T_{n_0} is, mod 1, in the open arc (3/8, 5/8). Take n = n_0 + ceil(1/(4q)). The shift ceil(1/(4q)) q lies in [1/4, 1/4 + q), contained in [1/4, 3/4), so T_n mod 1 lies in (5/8, 11/8), which is disjoint from (3/8, 5/8) mod 1.

Since n_0 q -> infinity, n = (1 + o(1)) n_0. Also n r <= (1+o(1))(eta (r/q)^(1/3) + r) -> 0, and s^2 = nq(1-q) -> infinity. Let k be an integer nearest to T_n; |k - nq| <= 1/2 + 1/6. By (2), min(P(B<=k), P(B>=k)) >= 1/2 + (2 pi)^(-1/2) s^(-1)/8 - o(1/s). For small nr, (1-r)^(-n)/2 <= 1/2 + nr. So (1) holds, for large index, as soon as n r s <= 1/30, because 1/(8 (2 pi)^(1/2)) > 0.049. But n r s <= n^(3/2) r q^(1/2) = (1+o(1)) eta^(3/2). So eta = 1/20 works: a bet on S is undefeated at n >= n_0, and N(p) >= eta (q r^2)^(-1/3) = (1+o(1)) eta Q(p), a contradiction.

Together with Section 5 this proves the first assertion of the theorem.

## 7. The constant at an edge

**Rotation density and return gaps.** We use one standard fact, Kronecker's density theorem in dimension one: if q is irrational, the forward orbit {nq mod 1 : n = 1, 2, 3, ...} is dense in R/Z. (It is not proved here.) Its consequence for gaps is as follows.

**Lemma 6.** Let q in (0,1) be FIXED and eta > 0. There is M = M(q,eta) such that for every t in D(q), every block of M consecutive positive integers contains an n for which nq is within eta of t in R/Z.

*Proof.* Let q be irrational. Cover R/Z by finitely many open arcs of length less than eta. By density each arc contains a point nq with n >= 1; let M be the largest of the finitely many n chosen. Then the finite initial segment {q, 2q, ..., Mq} is an eta-net: every point of the circle is within eta of one of its points. A block of M consecutive positive integers has the form n_1 + 1, ..., n_1 + M with n_1 >= 0, and {(n_1 + i)q : 1 <= i <= M} is the translate by n_1 q of that net. A translate of an eta-net is an eta-net, so some (n_1 + i)q is within eta of t. If q = a/b in lowest terms, nq mod 1 has period b in n and takes every value of D(q) in each period, so M = b works, even with distance 0. QED

M depends on q and eta and is not bounded uniformly in q. This is harmless, because q is fixed in the edge statement and only r_j varies. The uniform bound of Section 6 does not use Lemma 6; it uses the elementary phase selection there.

**d(q).** If q is irrational, D(q) is the whole circle by density, so d(q) = 1/2. If q = a/b in lowest terms, b >= 2, then D(q) is the set of multiples of 1/b, all attained periodically in n. The distance from any point to this set is at most 1/(2b). For b = 2, (1-2q)/6 = 0 and d = 1/2; for b >= 3, d >= 1/2 - 1/6 = 1/3.

Fix m >= 3, q in (0,1), and p^(j) as in the statement; write r for r_j -> 0, let S be the two designated horses, B ~ Bin(n,q) and s^2 = nq(1-q). Put K = (2 d(q))^(2/3)(2 pi q(1-q))^(-1/3).

**Upper bound.** Let n = n_j be a horizon with an undefeated bet for p^(j). By Lemma 2 (merge the m - 2 other horses) there is a median point x = (x_1,x_2,x_3) for the triple ((1-r)(1-q), (1-r)q, r). For small r the entry r is the smallest and Proposition 5 gives n <= C_q r^(-2/3). So nr -> 0, P(N_3 = 0) -> 1 and x_3 = 0. By Lemma 3, x_2 = k is an integer satisfying (1). To bound limsup r^(2/3) n we may assume n -> infinity, hence s -> infinity. By (3), |k - nq| <= 1 for large j. Using (1-r)^(-n) >= 1 + nr, (1) and (2),
 nr/2 <= (2 pi)^(-1/2) s^(-1)(1/2 - |k - T_n|) + o(1/s) <= (2 pi)^(-1/2) s^(-1) d(q) + o(1/s),
because |k - T_n| >= dist(T_n, Z) = dist(nq - (1-2q)/6, Z) and the class of nq is in D(q). Multiplying by 2 n^(1/2): n^(3/2) r <= 2 d(q)(2 pi q(1-q))^(-1/2) + o(1), i.e. limsup r^(2/3) n <= K. Applied to n_j = N(p^(j)) (which is finite) this is the upper bound.

**Lower bound.** Let 0 < eta < 1/18, so that eta < d(q)/6. The minimum defining d(q) is attained at some t in the closed set D(q). Let M = M(q,eta) be as in Lemma 6; it does not depend on j. For every n with nq within eta of t mod 1, dist(T_n, Z) <= 1/2 - d(q) + eta. Choose such an n in the block of M integers starting at ceil((1 - 6 eta/d(q))K r^(-2/3)), where the bracket is positive, and let k be an integer nearest to T_n. As M is fixed and r -> 0, n = (1 + o(1))(1 - 6 eta/d(q))K r^(-2/3). Then nr -> 0, (nr)^2 = O(r^(2/3)) = o(1/s) since 1/s is of order r^(1/3), and by (2), (1) holds for large j if
 n r/2 <= (2 pi)^(-1/2) s^(-1)(d(q) - eta) - o(1/s), i.e. n^(3/2) r <= 2(d(q) - eta)(2 pi q(1-q))^(-1/2) - o(1).
The left side tends to (1 - 6 eta/d(q))^(3/2) K^(3/2) = (1 - 6 eta/d(q))^(3/2) 2 d(q)(2 pi q(1-q))^(-1/2), and (1 - 6 eta/d)^(3/2) <= 1 - 6 eta/d < 1 - eta/d. So the inequality holds for large j. By Lemma 3, applied to the original vector p^(j) with its m horses, a bet supported on S is undefeated at n, so liminf r^(2/3) N(p^(j)) >= (1 - 6 eta/d(q)) K. Let eta -> 0.

Hence r_j^(2/3) N(p^(j)) -> K, however r_j is shared among the other m - 2 horses. This completes the proof.

## 8. External facts, and what is not explicit

The proof is self-contained apart from the following standard results, which are used without proof:

* the central limit theorem and Poisson convergence of Bin(n,c) with nc -> l (Range 2 of Section 3);
* the Berry-Esseen theorem (Section 4, for the size of w_0);
* density of the orbit of an irrational rotation (Kronecker), used in Section 7 for the value of d(q) and in Lemma 6. The bounded return gaps are deduced from it in Lemma 6;
* textbook analysis: Taylor and Fourier expansions, Fourier inversion on Z and Z^2, and compactness of [0, infinity].

The constants c and C of the uniform bound come from compactness arguments (Sections 3 and 6) and are not computed. In the edge statement q is fixed; no rate of convergence and no uniformity in q is claimed.

## 9. Scope of the computations (not used in the proof)

Because C is not computed, no finite search described here excludes undefeated bets at all later horizons. The computations therefore never claim a value of N(p). They report:

* H60(p): the largest n <= 60 Q(p) at which some bet, with no restriction on its stakes, is undefeated. Then H60(p) <= N(p). The external script finds H60 = 78 for p = (1,1,1)/3 and H60 = 133 for p = (9,1,1)/11.
* pair(q,r): the largest n, over all n, at which a bet supported on the two designated horses is undefeated, that is, at which (1) holds. Only bets on the designated pair are examined, and P(N_Z = 0) = (1-r)^n is the probability of the no-tail regime, in which no other horse wins a race. Again pair(q,r) <= N(p). Section 7 shows that pair(q,r) and N(p) agree to leading order as r -> 0 with q fixed; it does not show that they are equal for a given r.
* A comparison of one bet with 60 random rivals in a race with four horses. This is sampling and proves nothing about other rivals. (That bet is undefeated by (1), which is checked exactly.)

The restriction to two horses matters away from the edge. For p = (1,1,1)/3 no bet on two horses is undefeated at any n: adding the inequalities in (1) needs (2/3)^n (1 + max_k P(B = k)) >= 1; this fails for n >= 2, where the left side is at most (4/9)(3/2) = 2/3, and for n = 1 the left sides in (1) are at most 1/3 for one of the two inequalities. No bet on one horse is undefeated, since (1/3)^n < 1/2. But at n = 3 equal stakes on all three horses, x = (1,1,1), have maximum open half-plane mass 11/27 < 1/2, so that unrestricted bet is undefeated, and the unrestricted search finds qualifying horizons up to 78. This does not contradict the edge limit, which concerns r -> 0.
