"""Finite computations behind the paper on undefeated bets in horse races.

The proofs of the propositions, lemmas and theorem do not use this program.
Remarks in Section 3 of the paper use its table of races. A horizon in that
table is confirmed with integers: the largest probability of an open
half-plane through the point n b is computed exactly. A later horizon up to
60 Q(p) is excluded if the medians of the win counts do not add up to n, or
else by a half-plane with probability above 1/2. Both tests use integers.
A floating-point search proposes the half-plane. The horizons of bets on two
horses are exact.
"""
# Standard Library
from fractions import Fraction as Q
from functools import cmp_to_key
from math import atan2, comb, exp, gcd, isqrt, lgamma, log, pi, sqrt

# First Party
from ouropen_emit import Emitter

RACES = ((1, 1, 1), (3, 2, 2), (3, 3, 2), (3, 3, 1), (9, 1, 1))
SPLITS = (Q(1, 2), Q(1, 3), Q(1, 5), Q(1, 10))
RARE = (100, 1000, 10000)
REACH = 60


def scale(a):
    """Return Q(p) for p proportional to the decreasing weights a."""
    return (sum(a)**3 / ((a[1] + a[2]) * a[2]**2))**(1 / 3)


def reach(a):
    """Return the largest integer n <= REACH Q(p), found with integers."""
    n, low, high = 0, (a[1] + a[2]) * a[2]**2, (REACH * sum(a))**3
    while (n + 1)**3 * low <= high:
        n += 1
    return n


def medians(n, one, total):
    """Return the integer medians of the binomial law (n, one/total)."""
    mass, term, below = total**n, (total - one)**n, 0
    for k in range(n + 1):
        below += term
        if 2 * below >= mass:
            return [k, k + 1] if 2 * below == mass else [k]
        term = term * (n - k) * one // ((k + 1) * (total - one))


def largest_half_plane(n, a, x):
    """Return sum(a)^n times the largest open half-plane mass through x."""
    rays = {}
    for k in range(n + 1):
        for j in range(n - k + 1):
            u, v = j - x[1], k - x[2]
            if u or v:
                g = gcd(u, v)
                w = (comb(n, k) * comb(n - k, j) * a[0]**(n - j - k)
                     * a[1]**j * a[2]**k)
                rays[u // g, v // g] = rays.get((u // g, v // g), 0) + w

    def upper(s):
        return s[1] > 0 or (s[1] == 0 and s[0] > 0)

    def turn(s, t):
        if upper(s) != upper(t):
            return -1 if upper(s) else 1
        return s[1] * t[0] - s[0] * t[1]

    order = sorted(rays, key=cmp_to_key(turn))
    best = mass = end = 0
    size = len(order)
    for i, s in enumerate(order):
        # The sector [s, s + pi) has the mass of an open half-plane.
        if end < i:
            end, mass = i, 0
        while end < i + size:
            t = order[end % size]
            side = s[0] * t[1] - s[1] * t[0]
            if side > 0 or (side == 0 and s[0] * t[0] + s[1] * t[1] > 0):
                mass += rays[t]
                end += 1
            else:
                break
        best = max(best, mass)
        mass -= rays[s]
    return best


def heavy_side(n, a, x):
    """Return a direction in which a half-plane through x has a large mass.

    The search uses floating point and only the points near x. Its result
    proves nothing by itself. The function beaten checks it with integers.
    """
    total = sum(a)
    p = [t / total for t in a]
    points = []
    for j, k in near(n, a, x):
        i = n - j - k
        w = exp(lgamma(n + 1) - lgamma(i + 1) - lgamma(j + 1) - lgamma(k + 1)
                + i * log(p[0]) + j * log(p[1]) + k * log(p[2]))
        points.append((atan2(k - x[2], j - x[1]), w, j - x[1], k - x[2]))
    points.sort()
    size, best, side, mass, end = len(points), 0.0, None, 0.0, 0
    for i, (angle, w, u, v) in enumerate(points):
        while end < i + size:
            t = points[end % size][0] + (2 * pi if end >= size else 0)
            if t - angle >= pi - 1e-9:
                break
            mass += points[end % size][1]
            end += 1
        if mass > best:
            best, side = mass, (u, v)
        mass -= w
    return side


def near(n, a, x):
    """Yield the counts (j, k) of the last two horses near x, without x."""
    total = sum(a)
    wide = [isqrt(25 * n * t // total) + 6 for t in a]
    for k in range(max(0, x[2] - wide[2]), min(n, x[2] + wide[2]) + 1):
        for j in range(max(0, x[1] - wide[1]),
                       min(n - k, x[1] + wide[1]) + 1):
            if (j, k) != (x[1], x[2]):
                yield j, k


def beaten(n, a, x):
    """Confirm with integers that an open half-plane at x exceeds 1/2.

    Only some points of the half-plane are added up, so a total above 1/2 is
    a proof that the bet x/n is not undefeated.
    """
    u, v = heavy_side(n, a, x)
    mass = 0
    for j, k in near(n, a, x):
        side = u * (k - x[2]) - v * (j - x[1])
        if side > 0 or (side == 0
                        and u * (j - x[1]) + v * (k - x[2]) > 0):
            mass += (comb(n, k) * comb(n - k, j) * a[0]**(n - j - k)
                     * a[1]**j * a[2]**k)
    return 2 * mass > sum(a)**n


def last_found(a):
    """Return the largest n <= REACH Q(p) with an undefeated bet, and n b.

    A later n is passed over only if the medians of the counts do not add up
    to n or if beaten confirms a half-plane. Both tests use integers. The
    last two values count the horizons that were passed over in these ways.
    """
    total = sum(a)
    no_sum = planes = 0
    for n in range(reach(a), 0, -1):
        x = [medians(n, t, total)[0] for t in a]
        if sum(x) != n:
            no_sum += 1
        elif beaten(n, a, x):
            planes += 1
        elif 2 * largest_half_plane(n, a, x) <= total**n:
            return n, x, no_sum, planes
        else:
            raise ValueError(f'No half-plane was proposed for {a} at {n}')
    return 0, None, no_sum, planes


def pair_horizon(q, rare):
    """Return the last horizon of the bets on two horses, for r = 1/rare.

    The two horses win with probabilities (1 - r)(1 - q) and (1 - r) q. The
    scan ends when the largest binomial probability is below
    (1 - r)^(-n) - 1. It does not grow with n, so no later n qualifies.
    """
    one, total = q.numerator, q.denominator
    last = n = 0
    while True:
        n += 1
        stay, full = (rare - 1)**n, rare**n
        mass = total**n
        mode = (n + 1) * one // total
        top = comb(n, mode) * one**mode * (total - one)**(n - mode)
        if (full - stay) * mass > top * stay:
            return last
        low = medians(n, one, total)[0]
        term, below = (total - one)**n, 0
        for k in range(low + 1):
            below += term
            if k < low:
                term = term * (n - k) * one // ((k + 1) * (total - one))
        if 2 * stay * min(below, mass - below + term) >= full * mass:
            last = n


def scaled_down(n, rare):
    """Return n r^(2/3) for r = 1/rare, rounded down to three decimals.

    The entry k/1000 is the largest with k^3 rare^2 <= (1000 n)^3, which is
    decided with integers. So the printed entry is a true lower bound.
    """
    k = int(1000 * n * rare**(-2 / 3)) + 2
    while k**3 * rare**2 > (1000 * n)**3:
        k -= 1
    return f'{k // 1000}.{k % 1000:03d}'


def depth(q):
    """Return d(q) for a rational q."""
    b, shift = q.denominator, (1 - 2 * q) / 6
    return Q(1, 2) - min(abs(shift - Q(i, b) - round(shift - Q(i, b)))
                         for i in range(b))


def limit(q):
    """Return the limit of r^(2/3) N."""
    return (2 * float(depth(q)))**(2 / 3) / (2 * pi * q * (1 - q))**(1 / 3)


def threshold(q, steps):
    """Return the largest r at which a pair bet is undefeated at each n.

    This is the inequality of the two-horse lemma solved for r, in floating
    point. The picture of the paper draws it.
    """
    out = []
    for n in range(1, steps + 1):
        mode = int((n + 1) * q)
        first = max(0, mode - int(9 * sqrt(n * q * (1 - q))) - 9)
        term = exp(lgamma(n + 1) - lgamma(first + 1) - lgamma(n - first + 1)
                   + first * log(q) + (n - first) * log(1 - q))
        below, k = term, first
        while below < .5:
            term *= (n - k) * q / ((k + 1) * (1 - q))
            k += 1
            below += term
        inside = min(below, 1 - below + term)
        out.append(max(0.0, 1 - (2 * inside)**(-1 / n)))
    return out


def fraction(q):
    return f'{q.numerator}/{q.denominator}'


def main():
    out = Emitter()
    rows, ratios, passed = [], {}, [0, 0]
    for a in RACES:
        n, x, no_sum, planes = last_found(a)
        passed = [passed[0] + no_sum, passed[1] + planes]
        ratios[a] = (1 + n) / scale(a)
        rows.append(f'$({a[0]},{a[1]},{a[2]})/{sum(a)}$&${n}$&'
                    f'$({x[0]},{x[1]},{x[2]})/{n}$&${scale(a):.2f}$&'
                    f'${ratios[a]:.1f}$' + r'\\')
    out.emit_table('races', '\n'.join(rows))
    out.check('races of the table: every win count has one median only, at '
              'each n up to 60 Q(p)',
              all(len(medians(n, t, sum(a))) == 1 for a in RACES
                  for t in set(a)
                  for n in range(1, reach(a) + 1)))
    out.check('races of the table: of the 987 later horizons 479 have medians '
              'with another sum, and 508 a half-plane confirmed with integers',
              passed == [479, 508])
    out.check('equal horses: ratio above 33', ratios[1, 1, 1] > 33)
    out.check('equal horses, n = 3: largest mass 11/27',
              largest_half_plane(3, (1, 1, 1), (1, 1, 1)) == 11)

    # A rival close to the bet (1,1,1)/3 stakes slightly less than 1/3 on the
    # first horse and splits the rest equally between the other two. For 3 not
    # dividing n it wins exactly if the first horse wins fewer than n/3 races.
    fewer = [sum(comb(n, k) * 2**(n - k) for k in range(n // 3 + 1))
             for n in (4, 5)]
    out.check('equal horses: the rival with less on the first horse and '
              'equal stakes on the others wins with 48/81 at n = 4 and '
              '112/243 at n = 5', fewer == [48, 112])

    rows = []
    for q in SPLITS:
        cells = [f'${scaled_down(pair_horizon(q, s), s)}$' for s in RARE]
        rows.append(f'${fraction(q)}$&${fraction(depth(q))}$&'
                    + '&'.join(cells) + f'&${limit(q):.3f}$' + r'\\')
    out.emit_table('edges', '\n'.join(rows))

    small = {}
    for b in range(2, 61):
        for i in range(1, b):
            if gcd(i, b) == 1:
                small[Q(i, b)] = depth(Q(i, b))
    least = min(small.values())
    out.check('least d(q) is 2/5, at 1/5 and 4/5 only', least == Q(2, 5)
              and [q for q in small if small[q] == least]
              == [Q(1, 5), Q(4, 5)])
    out.check('ratio at the edge q = 1/5 is below 0.51',
              limit(Q(1, 5)) * (1 / 5)**(1 / 3) < .51)
    out.save()


if __name__ == '__main__':
    main()
