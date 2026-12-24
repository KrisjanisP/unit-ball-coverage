"""Independent exact oracles for the external three-dimensional contact pilot."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


ZERO = (F(0), F(0), F(0))


def sgn(x):
    return (x > 0) - (x < 0)


def sqrt_rational(q):
    """Return sqrt(q) if rational; inputs throughout this module are nonnegative."""
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    if n * n == q.numerator and d * d == q.denominator:
        return F(n, d)
    return None


def sign_one(a, b, q):
    """Exact sign of a+b*sqrt(q), with no squaring before signs are known."""
    sa, sb = sgn(a), sgn(b)
    if not b or not q:
        return sa
    if not sa or sa == sb:
        return sb
    return sa * sgn(a * a - b * b * q)


def sqrt_interval(q, bits):
    den = 1 << bits
    t = isqrt((q.numerator << (2 * bits)) // q.denominator)
    return F(t, den), F(t + 1, den)


def compare(x, y):
    """Compare (rational, coefficient, radicand) triples exactly.

    After rational radicals are removed and proportional irrational radicals
    combined, 1 and the two remaining radicals are Q-linearly independent.
    Therefore a strict interval separation must eventually be found.
    """
    a = x[0] - y[0]
    b, q = x[1:]
    c, r = -y[1], y[2]
    if b and (t := sqrt_rational(q)) is not None:
        a, b = a + b * t, 0
    if c and (t := sqrt_rational(r)) is not None:
        a, c = a + c * t, 0
    if not b:
        return sign_one(a, c, r)
    if not c:
        return sign_one(a, b, q)
    t = sqrt_rational(r / q)
    if t is not None:
        return sign_one(a, b + c * t, q)
    bits = 8
    while True:
        qlo, qhi = sorted(b * v for v in sqrt_interval(q, bits))
        rlo, rhi = sorted(c * v for v in sqrt_interval(r, bits))
        if a + qlo + rlo > 0:
            return 1
        if a + qhi + rhi < 0:
            return -1
        bits *= 2


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(c, v):
    return tuple(c * x for x in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm(v):
    return dot(v, v)


@dataclass(frozen=True)
class Point:
    """An affine point along a rational vector, with one rational radicand."""

    base: tuple
    direction: tuple = ZERO
    radicand: F = F(0)

    def square_distance(self, target):
        diff = sub(self.base, target)
        if not self.radicand or self.direction == ZERO:
            return norm(diff), 0, F(0)
        return (norm(diff) + norm(self.direction) * self.radicand,
                2 * dot(diff, self.direction), self.radicand)

    def same_as(self, other):
        return all(compare((a, b, self.radicand), (c, d, other.radicand)) == 0
                   for a, b, c, d in zip(
                       self.base, self.direction, other.base, other.direction))


@dataclass(frozen=True)
class Case:
    name: str
    radius: int
    seed: tuple
    rows: tuple  # input order: ((label, (x, y, z)), ...)

    def wire(self):
        head = (len(self.rows), self.radius, *self.seed)
        return "\n".join(" ".join(map(str, row)) for row in
                         [head, *((label, *p) for label, p in self.rows)]) + "\n"


@dataclass(frozen=True)
class Candidate:
    support: tuple
    centre: Point
    ids: tuple
    distance: tuple


@dataclass(frozen=True)
class Optimum:
    seed_ids: tuple
    distance: tuple
    winners: tuple

    @property
    def count(self):
        return len(self.winners[0].ids)


def section_nearest(s, r, sites):
    """Find a unique nearest point on the intersection of 1-3 spheres.

    If h is relative to the first site, the equal-distance affine flat is
    given by <h, p - p0> = ||p - p0||^2/2. Orthogonalize the constraints
    sequentially, shifting h only in the new direction, so the resulting h
    is the orthogonal projection of the origin onto this flat.
    """
    p0 = sites[0]
    basis = []
    h = ZERO
    for p in sites[1:]:
        constraint = sub(p, p0)
        v = constraint
        for u, u2 in basis:
            v = sub(v, mul(dot(v, u) / u2, u))
        v2 = norm(v)
        if not v2:
            return None
        basis.append((v, v2))
        gap = norm(constraint) / 2 - dot(h, constraint)
        h = add(h, mul(gap / v2, v))
    radius2 = r * r - norm(h)
    if radius2 < 0:
        return None
    centre = add(p0, h)
    if not radius2:
        return Point(centre)
    # The closest section point lies along the flattened direction to the seed.
    v = sub(s, centre)
    for u, u2 in basis:
        v = sub(v, mul(dot(v, u) / u2, u))
    v2 = norm(v)
    if not v2:
        return None  # non-singleton section, no unique nearest point
    q = radius2 / v2
    if (t := sqrt_rational(q)) is not None:
        return Point(add(centre, mul(t, v)), radicand=q)
    return Point(centre, v, q)


def hits(case, point):
    r2 = case.radius ** 2
    ids = []
    for label, p in case.rows:
        a, b, q = point.square_distance(p)
        if sign_one(a - r2, b, q) <= 0:
            ids.append(label)
    return tuple(ids)


def nearest_oracle(case):
    """Enumerate *all* supports, in cardinality order; no menu pruning."""
    s = tuple(map(F, case.seed))
    r = F(case.radius)
    rows = [(label, tuple(map(F, p))) for label, p in case.rows]
    # Different labels at the same site participate in scores and tie order.
    seed = Point(s)
    seed_ids = hits(case, seed)
    winners = [Candidate((), seed, seed_ids, (F(0), 0, F(0)))]
    best_count, best_dist = len(seed_ids), winners[0].distance
    for size in (1, 2, 3):
        for subset in combinations(rows, size):
            labels, sites = zip(*subset)
            point = section_nearest(s, r, sites)
            if point is None:
                continue
            ids = hits(case, point)
            dist = point.square_distance(s)
            order = compare(dist, best_dist) if len(ids) == best_count else 0
            if len(ids) > best_count or (len(ids) == best_count and order < 0):
                best_count, best_dist = len(ids), dist
                winners.clear()
            if len(ids) == best_count and order <= 0:
                winners.append(Candidate(labels, point, ids, dist))
    return Optimum(seed_ids, best_dist, tuple(winners))


def solve(matrix, rhs):
    """Small rational elimination, used only by the independent count check."""
    a = [list(map(F, row)) + [F(y)] for row, y in zip(matrix, rhs)]
    n = len(a)
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return None
        a[j], a[p] = a[p], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def meb_count(case):
    """Maximum count via the MEB support of an optimal hit set (at most four).

    For any nonempty feasible subset its MEB fits in r and is centered on the
    affine circumcentre of an affinely independent support. Score all these
    rational centers on the complete input. No seed or section points enter.
    """
    sites = tuple(dict.fromkeys(p for _, p in case.rows))
    best = 0
    r2 = case.radius ** 2
    for size in (1, 2, 3, 4):
        for p0, *others in combinations(sites, size):
            v = [sub(p, p0) for p in others]
            coefs = solve([[2 * dot(a, b) for b in v] for a in v],
                          [norm(a) for a in v])
            if coefs is None:
                continue
            center = p0
            for c, a in zip(coefs, v):
                center = add(center, mul(c, a))
            count = sum(norm(sub(center, p)) <= r2 for _, p in case.rows)
            best = max(best, count)
    return best


def union_labels(case, seed_count):
    """Compute the specified union of eligible leaves; retain original order."""
    step = 2 * case.radius

    def leaves(rows, axis):
        if axis == 3:
            if len(rows) > seed_count:
                selected.update(label for label, _ in rows)
            return
        last_start = None
        for a in sorted({p[axis] for _, p in rows}):
            if last_start is not None and a <= last_start + step:
                continue
            last_start = a
            leaves([(label, p) for label, p in rows
                    if a <= p[axis] <= a + 2 * step], axis + 1)

    selected = set()
    leaves(case.rows, 0)
    return tuple(label for label, _ in case.rows if label in selected)


def positive_triple_projection(case, candidate, sites):
    """Check optional normal gate using geometric Cramer's rule in Q(sqrt(q))."""
    point = candidate.centre
    q = point.radicand
    if len(candidate.support) != 3 or not q:
        return True

    def times(v, w):
        return v[0] * w[0] + v[1] * w[1] * q, v[0] * w[1] + v[1] * w[0]

    def det(cols):
        # Multilinearity of determinant; the vector representation stays exact
        # even when q is a rational square and direction was flattened to zero.
        a, b, c = cols
        cross = tuple(sub(times(b[j], c[k]), times(b[k], c[j]))
                      for j, k in ((1, 2), (2, 0), (0, 1)))
        return tuple(map(sum, zip(*(times(v, w) for v, w in zip(a, cross)))))

    normals = [tuple(zip(sub(point.base, sites[label]), point.direction))
               for label in candidate.support]
    target = tuple(zip(sub(case.seed, point.base), mul(-1, point.direction)))
    den_sign = sign_one(*det(normals), q)
    if not den_sign:
        raise ArithmeticError("positive-radius triple section has singular normals")
    for j in range(3):
        cols = normals.copy()
        cols[j] = target
        if den_sign * sign_one(*det(cols), q) < 0:
            return False
    return True


def menu_winners(case, optimum, flags, selected):
    """Apply the external traversal order *only* to already-known exact ties."""
    seed_ids = set(optimum.seed_ids)
    missed = [label for label in selected if label not in seed_ids]
    covered = [label for label in selected if label in seed_ids]
    pos = {label: i for i, label in enumerate(missed + covered)}
    by_label = dict(case.rows)
    winners = []
    for cand in optimum.winners:
        if any(label not in pos for label in cand.support):
            continue
        support = tuple(sorted(cand.support, key=pos.__getitem__))
        if support and support[0] in seed_ids:
            if "--no-miss" not in flags or len(support) == 1:
                continue
        winners.append(Candidate(support, cand.centre, cand.ids, cand.distance))
    winners.sort(key=lambda c: tuple(pos[label] for label in c.support))
    if not winners:
        raise ArithmeticError(f"{case.name}: no optimal menu witness")
    first = winners[0]
    if "--no-normal" in flags:
        return first, first
    normal_first = next((c for c in winners
                         if positive_triple_projection(case, c, by_label)), None)
    if normal_first is None:
        raise ArithmeticError(f"{case.name}: no normal-safe optimal menu witness")
    return first, normal_first
