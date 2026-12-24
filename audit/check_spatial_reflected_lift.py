"""Finite exact checks of the reflected lift identity, not a runtime bound.

Run: python3 -B audit/check_spatial_reflected_lift.py (also under -O).
All square roots in these fixtures are rational and checked as such.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

from check_cubic_anchor_reduction import add, dot, sub, require
from check_spatial_miss_peeling import affine_closest, closest, linear


def rational_sqrt(x):
    x = F(x)
    require(x >= 0, ('negative radicand', x))
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    require(n*n == x.numerator and d*d == x.denominator,
            ('irrational fixture lift', x))
    return F(n, d)


def reflected(points, c=None):
    if c is None:
        c = max(dot(p, p) for p in points)
    result = []
    for p in points:
        h = rational_sqrt(c-dot(p, p))
        result.extend([(*p, h), (*p, -h)])
    return c, result


def miniball4(points):
    """Enumerate unconstrained circumballs of independent supports in R^4."""
    best = None
    for size in range(1, min(5, len(points))+1):
        for support in combinations(points, size):
            base = support[0]
            directions = [sub(p, base) for p in support[1:]]
            weights = linear([[dot(x, y) for y in directions] for x in directions],
                             [dot(x, x)/2 for x in directions])
            if weights is None:
                continue
            center = add(base, tuple(sum((weights[i]*directions[i][j]
                                          for i in range(len(weights))), F(0))
                                     for j in range(4)))
            delta = sub(center, base)
            radius2 = dot(delta, delta)
            if (best is None or radius2 < best[1]) and all(
                    dot(sub(center, p), sub(center, p)) <= radius2 for p in points):
                best = center, radius2
    require(best is not None, '4D minimum ball support missing')
    return best


def stereo(t):
    """Stereographic parametrization of the radius-2 sphere in R^4."""
    t = tuple(map(F, t))
    den = 1 + dot(t, t)
    return tuple(4*x/den for x in t), 2*(1-dot(t, t))/den


def main():
    anchor = (F(2), F(0), F(0))  # Equator, forcing C=4.
    params = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
              (1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    generated = [stereo(t) for t in params]
    require(all(dot(p, p)+h*h == 4 for p, h in generated), 'stereographic sphere')
    face = [p for p, _ in generated[:4]]
    tetra = [p for p, _ in generated[4:]]
    cases = [
        ('zero', [(0, 0, 0)]),
        ('zero duplicates', [(0, 0, 0), (0, 0, 0)]),
        ('single', [(2, 0, 0)]),
        ('below', [anchor, stereo((F(1, 5), 0, 0))[0]]),
        ('equal', [(1, 0, 0)]),
        ('above', [anchor, stereo((F(1, 3), 0, 0))[0]]),
        ('edge', [anchor, face[0], face[1]]),
        ('proper face', [anchor, *face]),
        ('origin inside tetrahedron', [anchor, *tetra]),
        ('duplicates', [anchor, face[0], face[1], face[0]]),
    ]
    # Subsets retain the equatorial anchor, so every stereographic height is
    # still a rational square root for the C computed from that subset.
    for size in range(4):
        for part in combinations(face[:3], size):
            cases.append(('stereo subset', [anchor, *part]))

    regimes = Counter()
    proper_face = 0
    for name, raw in cases:
        points = [tuple(map(F, p)) for p in raw]
        c, lifted = reflected(points)
        v, norm = closest(points)
        center, radius2 = miniball4(lifted)
        require(center == (*v, F(0)) and radius2 == c-norm,
                (name, points, center, radius2, v, c-norm))
        regimes['delta<1' if norm < 1 else 'delta=1' if norm == 1 else 'delta>1'] += 1
        if name == 'proper face':
            require(v == (F(4, 3), F(0), F(0)) and norm > 0 and
                    all(dot(v, p) == norm for p in face) and dot(v, anchor) > norm and
                    v == tuple(sum(p[j] for p in face)/4 for j in range(3)),
                    'expected nonzero relative-interior closest point in a proper face')
            proper_face += 1
        if name == 'origin inside tetrahedron':
            projection = affine_closest(tetra, (F(0),)*3)
            require(norm == 0 and projection is not None and
                    projection[0] == (F(0),)*3 and min(projection[1]) > 0,
                    'origin must be in tetrahedron interior')
        if name in ('zero', 'zero duplicates'):
            require(c == 0 and radius2 == 0, 'zero C')
    require(all(regimes[x] for x in ('delta<1', 'delta=1', 'delta>1')) and proper_face,
            ('missing fixture regime', regimes))
    print(f'PASS {len(cases)} exact cases; decision regimes {dict(sorted(regimes.items()))}')
    print(f'PASS nonzero relative-interior nearest point in proper face: {proper_face}; '
          'stereographic subsets: 8; zero-C cases: 2')
    # The manuscript tests a squared radius H-1 with H >= 1. Include a
    # nonzero vector below unit length, when H differs from max ||a||^2.
    for points, feasible in [([(F(3,5), 0, 0)], False),
                             ([(1, 0, 0)], True),
                             ([anchor, *face], True),
                             ([anchor, *tetra], False)]:
        h = max(F(1), *(dot(p, p) for p in points))
        _, lifted = reflected(points, h)
        center, radius2 = miniball4(lifted)
        require((radius2 <= h-1) == feasible, 'manuscript squared-radius test')
        if feasible:
            x = center[:3]
            # Equivalent to testing a·(x/||x||) >= 1, without taking a root.
            require(dot(x, x) > 0 and all(dot(a, x) > 0 and
                    dot(a, x)**2 >= dot(x, x) for a in points),
                    'normalised centre must satisfy every closed cap')
    print('PASS manuscript radius threshold and recovered directions: 4 fixtures')
    print('Finite exact verification only, not a proof or timing certification.')


if __name__ == '__main__':
    main()
