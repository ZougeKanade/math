"""An exact, finite check of (6) and (7). Only the Python standard library.

Missing tuples have mass zero. A key is an ordered tuple of positive counts.
The program rejects floating-point parameters and uses rational arithmetic.
No conclusion about infinitely many denominators follows from this check.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import ceil, factorial, prod


def require(test, reason):
    if not test:
        raise ValueError(reason)


def rational(x):
    require(type(x) in (int, Q), 'expected an exact number')
    return Q(x)


def rows(K, n, eta, C, theta, z):
    require(type(K) is int and type(n) is int and K > 0 and n > 0, 'dimensions')
    eta, C, theta = map(rational, (eta, C, theta))
    require(eta > 0 and C > 0 and 0 < theta < 1, 'parameters')
    require(z.get((n,), 0) == -1, 'first layer')
    level = ceil(n * theta)
    out = [defaultdict(Q) for _ in range(K)]
    for k, mass in z.items():
        mass = rational(mass)
        require(type(k) is tuple and 1 <= len(k) <= K, 'layer')
        require(all(type(a) is int and a > 0 for a in k) and sum(k) == n, 'counts')
        if mass == 0:
            continue
        j = len(k)
        v = Q(n, factorial(j) * prod(k))
        require(-v <= mass <= C * v, 'box')
        require(min(k) >= n * eta, 'support')
        require(all(z.get(a, 0) == mass for a in permutations(k)), 'symmetry')
        for r in range(min(j, K - 1) + 1):
            # Permute positions. Equal values in different positions have
            # different injections. For r=0 there is exactly one injection.
            for e in permutations(range(j), r):
                y = tuple(k[i] for i in e)
                if sum(y) < level:
                    out[r][y] += mass
    return [{a: v for a, v in row.items() if v} for row in out]


def variation(row):
    return sum(map(abs, row.values()), Q(0))


def accepts(K, n, eta, C, theta, z):
    return all(variation(row) <= Q(1, n) for row in rows(K, n, eta, C, theta, z))


def example():
    z = {(12,): -1, (3, 9): -Q(1, 6), (9, 3): -Q(1, 6), (6, 6): Q(7, 6)}
    z.update({k: Q(1, 18) for k in permutations((3, 3, 6))})
    p = (3, 12, Q(1, 4), 7)
    boundary = Q(1, 2)
    above = boundary + Q(1, 120)
    for theta, expected, ok in [
        (boundary, [{}, {}, {}], True),
        (above, [{}, {(6,): Q(5, 2)}, {(3, 3): Q(1, 3)}], False),
    ]:
        got = rows(*p, theta, z)
        require(got == expected, 'unexpected collected mass')
        require(accepts(*p, theta, z) == ok, 'wrong decision')
        print('level', theta, 'integer cutoff', ceil(12 * theta),
              'variation', *(str(variation(r)) for r in got), 'accepted', ok)
    # Inclusive tolerance. K=1 leaves only the empty projection of mass -1.
    require(accepts(1, 1, 1, 1, boundary, {(1,): -1}), 'tolerance endpoint')
    require(not accepts(1, 2, 1, 1, boundary, {(2,): -1}), 'empty row')
    for expected, args in [
        ('symmetry', (*p, boundary, {k: v for k, v in z.items() if k != (6, 3, 3)})),
        ('box', (3, 12, Q(1, 4), Q(69, 10), boundary, z)),
        ('support', (3, 12, Q(26, 100), 7, boundary, z)),
        ('first layer', (*p, boundary, {**z, (12,): 0})),
    ]:
        try:
            rows(*args)
        except ValueError as exc:
            require(str(exc) == expected, 'unexpected rejection')
        else:
            raise ValueError('missed ' + expected)
    print('Exact finite checks passed.')


if __name__ == '__main__':
    example()
