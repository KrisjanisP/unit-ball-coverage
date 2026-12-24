"""Finite exact 3D reduction control; deliberately slow, not a cutting.

Run: python3 -B audit/check_cubic_anchor_reduction.py (also with -O).
Quadratic points are kept in one local field per candidate, with no floats.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import oracle


def require(ok, message):
    if not ok:
        raise AssertionError(message)


class Q:
    """a + b sqrt(q), with rational q >= 0; normalize rational roots."""
    def __init__(self, a=0, b=0, q=0):
        a, b, q = F(a), F(b), F(q)
        require(q >= 0, 'negative radicand')
        n, d = isqrt(q.numerator), isqrt(q.denominator)
        if n*n == q.numerator and d*d == q.denominator:
            a, b, q = a + b*F(n, d), F(0), F(0)
        self.a, self.b, self.q = a, b, q if b else F(0)

    def pair(self, other):
        other = other if isinstance(other, Q) else Q(other)
        require(not self.q or not other.q or self.q == other.q, 'mixed fields')
        return other, self.q or other.q

    def __add__(self, other):
        other, q = self.pair(other)
        return Q(self.a + other.a, self.b + other.b, q)
    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b, self.q)

    def __sub__(self, other):
        return self + (-other if isinstance(other, Q) else -F(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other, q = self.pair(other)
        return Q(self.a*other.a + self.b*other.b*q,
                 self.a*other.b + self.b*other.a, q)
    __rmul__ = __mul__

    def sign(self):
        a, b, q = self.a, self.b, self.q
        if not b:
            return (a > 0) - (a < 0)
        if not a or (a > 0) == (b > 0):
            return 1 if b > 0 else -1
        c = a*a - b*b*q
        require(c != 0, 'irrational root unexpectedly rational')
        return (1 if a > 0 else -1) * (1 if c > 0 else -1)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), 0)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def mul(k, a):
    return tuple(k*x for x in a)


def householder(pole, v):
    w = sub(pole, (F(0), F(0), F(1)))
    return sub(v, mul(2*dot(w, v)/dot(w, w), w)) if dot(w, w) else v


def contacts(c, r, d, s):
    delta = sub(d, c)
    z = dot(delta, delta)
    if not z:
        return []  # coincident or concentric
    t = (r-s+z)/(2*z)
    h = add(c, mul(t, delta))
    q = (r-t*t*z)/z
    if q < 0:
        return []
    v = (-delta[1], delta[0])
    return [tuple(Q(h[i], sign*v[i], q) for i in range(2))
            for sign in ((1,) if not q else (-1, 1))]


def planar(disks):
    """Score centres, extrema, pair contacts and an exterior representative.

    Every nonempty arrangement face has a boundary unless it is the exterior;
    closed sides weakly improve on approaching its boundary. Every arc has an
    endpoint contact or belongs to an isolated circle, covered by an extremum.
    """
    candidates = [(Q(0), Q(0))]
    bound = F(1)
    for c, r, outside, weight in disks:
        require(r > 0 and weight > 0, 'regular positive circles')
        bound = max(bound, abs(c[0])+r+2, abs(c[1])+r+2)
        candidates.append(tuple(Q(x) for x in c))
        for axis in (0, 1):
            for sign in (-1, 1):
                candidates.append(tuple(Q(c[j], sign if j == axis else 0, r)
                                        for j in range(2)))
    candidates.append((Q(bound), Q(bound)))
    for (c, r, _, _), (d, s, _, _) in combinations(disks, 2):
        candidates.extend(contacts(c, r, d, s))
    best = -1
    winner = None
    for x, y in candidates:
        score = 0
        for (cx, cy), r, outside, weight in disks:
            sign = ((x-cx)*(x-cx) + (y-cy)*(y-cy) - r).sign()
            score += weight * (sign >= 0 if outside else sign <= 0)
        if score > best:
            best, winner = score, (x, y)
    return best, winner


def witness(anchor, pole, xy):
    x, y = xy
    z = x*x + y*y
    den = 1+z
    require(den.sign() > 0, 'positive stereo denominator')
    numer = (2*x, 2*y, z-1)
    # Householder coefficients are rational; retain a positive denominator.
    w = sub(pole, (F(0), F(0), F(1)))
    if dot(w, w):
        numer = sub(numer, mul((F(2)/dot(w, w))*dot(w, numer), w))
    return add(numer, mul(den, anchor)), den


def covered(points, numer, den):
    require(den.sign() > 0, 'positive denominator')
    return [i for i, p in enumerate(points)
            if (dot(sub(numer, mul(den, p)), sub(numer, mul(den, p))) - den*den).sign() <= 0]


def reduction(points, stats):
    points = [tuple(map(F, p)) for p in points]
    if not points:
        return 0, (tuple(Q(0) for _ in range(3)), Q(1)), []
    weights = Counter(points)
    best = -1
    result = None
    for anchor, anchor_weight in weights.items():
        regular, singletons = [], []
        for p, weight in weights.items():
            v = sub(p, anchor)
            norm = dot(v, v)
            if not norm or norm > 4:
                continue
            if norm == 4:
                singletons.append(mul(F(1, 2), v))
            else:
                regular.append((v, norm/2, weight))
        for u in singletons:
            stats['singleton'] += 1
            center = add(anchor, u)
            num, den = tuple(Q(x) for x in center), Q(1)
            indices = covered(points, num, den)
            if len(indices) > best:
                best, result = len(indices), (num, den, indices)
        for t in range(4*len(regular)+1):
            den = F(1+t*t+t**4)
            pole = (F(2*t)/den, F(2*t*t)/den, F(t*t+t**4-1)/den)
            require(dot(pole, pole) == 1, 'pole on sphere')
            if all(dot(v, pole) != b for v, b, _ in regular):
                break
            stats['pole_collision'] += 1
        else:
            raise AssertionError('pole search exhausted')
        disks = []
        for v, b, weight in regular:
            a = householder(pole, v)
            lead = a[2]-b
            require(lead != 0, 'pole off all regular boundaries')
            c = (-a[0]/lead, -a[1]/lead)
            r = (dot(a, a)-b*b)/(lead*lead)
            require(r > 0, 'positive radius')
            disks.append((c, r, lead > 0, weight))
            stats['outside' if lead > 0 else 'inside'] += 1
        score, xy = planar(disks)
        num, den = witness(anchor, pole, xy)
        indices = covered(points, num, den)
        # Compare every original label, not only the total, independently of
        # the signed projected expression (including duplicate locations).
        x, y = xy
        for p in points:
            v = sub(p, anchor)
            norm = dot(v, v)
            if 0 < norm < 4:
                a = householder(pole, v)
                b = norm/2
                projected = ((a[2]-b)*(x*x+y*y)+2*a[0]*x+2*a[1]*y-(a[2]+b)).sign() >= 0
                native = (dot(sub(num, mul(den, p)), sub(num, mul(den, p)))-den*den).sign() <= 0
                require(projected == native, 'projected/native label mismatch')
            else:
                native = (dot(sub(num, mul(den, p)), sub(num, mul(den, p)))-den*den).sign() <= 0
                expected = (norm == 0 or (norm == 4 and all(
                    (num[j] - den*(anchor[j]+v[j]/2)).sign() == 0
                    for j in range(3))))
                require(native == expected, 'anchor/singleton/empty label mismatch')
        # Singleton constraints were removed and can only add to this score.
        require(len(indices) >= anchor_weight+score, 'inverse witness score')
        if len(indices) > best:
            best, result = len(indices), (num, den, indices)
        # Pole is a separate candidate, evaluated using original distances.
        num = tuple(Q(x) for x in add(anchor, pole))
        den = Q(1)
        indices = covered(points, num, den)
        stats['pole'] += 1
        if len(indices) > best:
            best, result = len(indices), (num, den, indices)
    return best, (result[0], result[1]), result[2]


def main():
    z = (0, 0, 0)
    cases = [[], [z], [z, z, (1, 0, 0)], [(-1, 0, 0), (1, 0, 0)],
             [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0)],
             [z, (1,0,0), (0,1,0), (0,0,1)],
             [z, (0,0,-1), (0,0,2), (1,0,0), (-1,0,0)],
             [z, (0,0,-2), (0,0,-1), (0,0,1)]]
    rng = random.Random(20261124)
    for _ in range(25):
        cases.append([tuple(F(rng.randint(-4, 4), 2) for _ in range(3))
                      for _ in range(rng.randint(1, 6))])
    stats = Counter()
    for points in cases:
        actual, (num, den), indices = reduction(points, stats)
        expected = oracle(points) if points else 0
        require(actual == expected, f'oracle mismatch {points}: {actual} != {expected}')
        require(indices == covered(points, num, den) and len(indices) == actual,
                'returned witness and indices')
    unique, (num, den), _ = reduction([(-1, 0, 0), (1, 0, 0)], stats)
    require(unique == 2 and all(value.sign() == 0 for value in num),
            'two-apart unique centre')
    # Explicit pair contacts: tangency, two irrational crossings, coincidence,
    # and square-radicand handling in Q.
    require(len(contacts((F(0),F(0)), F(1), (F(2),F(0)), F(1))) == 1, 'tangent')
    require(len(contacts((F(0),F(0)), F(1), (F(1),F(0)), F(1))) == 2, 'crossings')
    require(not contacts((F(0),F(0)), F(1), (F(0),F(0)), F(1)), 'coincident')
    tangent_disks = [((F(0), F(0)), F(1), False, 1),
                     ((F(2), F(0)), F(1), False, 1)]
    require(planar(tangent_disks)[0] == 2, 'tangency-only optimum')
    opposite = [((F(0), F(0)), F(1), False, 2),
                ((F(0), F(0)), F(1), True, 3)]
    require(planar(opposite)[0] == 5, 'coincident opposite closed sides')
    require(Q(1, 2, 4).sign() == 1 and Q(1, -1, 1).sign() == 0, 'square roots')
    for name in ('inside', 'outside', 'singleton', 'pole_collision', 'pole'):
        require(stats[name] > 0, f'unexercised {name}')
    print(f'PASS: {len(cases)} exact 3D families vs independent support-subset oracle')
    print(f'PASS: native witnesses and labels; branch counts {dict(stats)}')
    print('Finite controls only; no cutting, asymptotic or cubic implementation claim.')


if __name__ == '__main__':
    main()
