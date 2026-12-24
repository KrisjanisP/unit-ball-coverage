"""Exact stopped-hierarchy audit against slow planar and 3D oracles.

Run with PYTHONPATH=src python3 -B audit/check_stopped_circle_depth.py,
and repeat with -O. This checks supplied schedules, not a complexity bound.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_cubic_anchor_reduction import (add, dot, householder, mul, planar,
                                          require, sub)
from check_radical_tower_signs import Rational, Quadratic
from cutting_column_exact import Circle, X, member_sign
from stopped_circle_depth import Cell, Graph, _leaf_candidates, solve
from spatial_unit_coverage import _pole, solve as spatial_solve
from verify import oracle


def tower(point):
    x, y = point
    require(x.q >= 0, 'negative lower radicand')
    low = Quadratic(Rational(), x.q)
    require(low.sign(y.radicand) >= 0, 'negative upper radicand')
    high = Quadratic(low, y.radicand)
    return high, ((x.h, x.v), (F(0), F(0))), (
        (y.base, F(0)), (F(y.sgn), F(0)))


def ops(r):
    def plus(*xs):
        z = r.value(0)
        for x in xs:
            z = r.add(z, x)
        return z
    def minus(x, y):
        return r.add(x, r.neg(y))
    return plus, minus


def circle_sign(r, x, y, c):
    plus, minus = ops(r)
    dx, dy = minus(x, r.value(c.x)), minus(y, r.value(c.y))
    return r.sign(plus(r.mul(dx, dx), r.mul(dy, dy), r.neg(r.value(c.r2))))


def check_planar(records, selections, stats):
    disks = [((c.x, c.y), c.r2, outside, weight)
             for c, inside, out in records
             for outside, weight in ((False, inside), (True, out)) if weight]
    expected, _ = planar(disks)
    actual, point, counts = solve(records, selections, trace=True)
    r, x, y = tower(point)
    labels = [(circle_sign(r, x, y, c) <= 0, circle_sign(r, x, y, c) >= 0)
              for c, _, _ in records]
    witness = sum(i*inside + o*outside
                  for (_, i, o), (inside, outside) in zip(records, labels))
    require(actual == expected == witness,
            f'planar mismatch {records}: oracle={expected} solve={actual} witness={witness}')
    depth = max(stats['deepest_split'], counts['deepest_split'])
    stats.update({k: v for k, v in counts.items() if k != 'deepest_split'})
    stats['deepest_split'] = depth
    return actual, point, counts, labels


def native(points, anchor, pole, point):
    """Homogeneous inverse projection and original-distance membership."""
    r, x, y = tower(point)
    plus, minus = ops(r)
    z = plus(r.mul(x, x), r.mul(y, y))
    den = plus(r.value(1), z)
    require(r.sign(den) > 0, 'positive homogeneous denominator')
    numer = [r.mul(r.value(2), x), r.mul(r.value(2), y),
             minus(z, r.value(1))]
    w = sub(pole, (F(0), F(0), F(1)))
    ww = dot(w, w)
    if ww:
        projection = plus(*(r.mul(r.value(w[j]), numer[j]) for j in range(3)))
        numer = [minus(numer[j], r.mul(r.value(2*w[j]/ww), projection))
                 for j in range(3)]
    numer = [plus(numer[j], r.mul(den, r.value(anchor[j]))) for j in range(3)]
    indices = []
    for i, p in enumerate(points):
        diff = [minus(numer[j], r.mul(den, r.value(p[j]))) for j in range(3)]
        if r.sign(minus(plus(*(r.mul(v, v) for v in diff)), r.mul(den, den))) <= 0:
            indices.append(i)
    return (r, numer, den), indices


def reduction(points, totals):
    points = [tuple(map(F, p)) for p in points]
    weights = Counter(points)
    best, result = -1, None
    for anchor, anchor_weight in weights.items():
        totals['anchors'] += 1
        regular, singletons = [], []
        for p, weight in weights.items():
            v = sub(p, anchor)
            norm = dot(v, v)
            if norm == 4:
                singletons.append(add(anchor, mul(F(1, 2), v)))
            elif 0 < norm < 4:
                regular.append((v, norm/2, weight))
        for center in singletons:
            indices = [i for i, p in enumerate(points)
                       if dot(sub(center, p), sub(center, p)) <= 1]
            if len(indices) > best:
                best, result = len(indices), (center, indices)
        for t in range(4*len(regular)+1):
            den = F(1+t*t+t**4)
            pole = (F(2*t)/den, F(2*t*t)/den, F(t*t+t**4-1)/den)
            if all(dot(v, pole) != b for v, b, _ in regular):
                break
        else:
            raise AssertionError('pole search exhausted')
        records = []
        for v, b, weight in regular:
            a = householder(pole, v)
            lead = a[2]-b
            require(lead != 0, 'pole collision')
            c = Circle(-a[0]/lead, -a[1]/lead,
                       (dot(a, a)-b*b)/(lead*lead))
            records.append((c, weight if lead < 0 else 0,
                            weight if lead > 0 else 0))
        supports = list(dict.fromkeys(c for c, _, _ in records))
        totals['sites'] += len(records)
        schedule = [supports[:1], supports[1:2], supports[2:]]
        score, point, counts, labels = check_planar(records, schedule, totals)
        center, indices = native(points, anchor, pole, point)
        require(len(indices) >= anchor_weight + score, 'native score too small')
        for (v, _, _), (inside, outside), (c, iw, ow) in zip(regular, labels, records):
            p = add(anchor, v)
            require((points.index(p) in indices) == (inside if iw else outside),
                    f'projected/native label mismatch for {c}')
        if len(indices) > best:
            best, result = len(indices), (center, indices)
        pole_center = add(anchor, pole)
        indices = [i for i, p in enumerate(points)
                   if dot(sub(pole_center, p), sub(pole_center, p)) <= 1]
        if len(indices) > best:
            best, result = len(indices), (pole_center, indices)
    require(result is not None and len(result[1]) == best, 'returned 3D indices')
    center, indices = result
    if isinstance(center[0], Quadratic):
        r, numer, den = center
        plus, minus = ops(r)
        checked = []
        for i, p in enumerate(points):
            diff = [minus(numer[j], r.mul(den, r.value(p[j]))) for j in range(3)]
            if r.sign(minus(plus(*(r.mul(v, v) for v in diff)), r.mul(den, den))) <= 0:
                checked.append(i)
    else:
        checked = [i for i, p in enumerate(points)
                   if dot(sub(center, p), sub(center, p)) <= 1]
    require(indices == checked, 'final original-distance membership mismatch')
    return best, result


def main():
    totals = Counter()
    # Inspect the native marks as well as oracle scores: an optimum alone need
    # not distinguish the two intersections or expose an omitted origin.
    horizontal = lambda y: Graph(None, 0, F(y))
    cell = Cell(X(-3), X(3), horizontal(-3), horizontal(3))
    a, b = Circle(0, 0, 4), Circle(2, 0, 4)
    marks = list(_leaf_candidates(cell, (a, b)))
    require(any(x == 0 and y == 0 for x, y in marks), 'missing leaf origin')
    require(any(x == 2 and y == 0 for x, y in marks), 'missing rightmost mark')
    pair = [(x, y) for x, y in marks
            if member_sign(a, x, y) == member_sign(b, x, y) == 0]
    require(len(pair) == 2 and all(x == 1 for x, _ in pair)
            and pair[0][1] < 0 < pair[1][1], 'missing same-x contact branch')
    # Figure 10(b): neither the origin nor a rightmost mark is the winner.
    moved = (Circle(0, F(1, 2), F(1, 4)), Circle(0, F(3, 2), F(1, 4)))
    value, pt, _ = solve([(c, 1, 0) for c in moved], [], trace=True)
    require(value == 2 and pt[0] == 0 and pt[1] == 1, 'isolated leaf tangency')
    # Each side excludes a mark on equality, including curved graph sides.
    right = Cell(X(0), X(2), horizontal(-1), horizontal(1))
    require(not list(_leaf_candidates(right, (Circle(1, 0, 1),))),
            'vertical boundary or origin admitted')
    top = Cell(X(-2), X(2), horizontal(-1), horizontal(0))
    require(not list(_leaf_candidates(top, (Circle(0, 0, 1),))),
            'horizontal boundary admitted')
    curved = Cell(X(-1), X(1), horizontal(0), Graph(Circle(0, 0, 1), 1))
    require(not list(_leaf_candidates(curved, (Circle(-1, 1, 1),))),
            'curved boundary admitted')
    value, pt, _ = solve([], [], trace=True)
    require(value == 0 and pt[0] == 0 and pt[1] == 0, 'empty input convention')
    value, _, _, _ = check_planar([(a, 1, 1)], [], totals)
    require(value == 2, 'rightmost leaf mark score')
    value, _, _, _ = check_planar([(a, 1, 1), (b, 1, 1)], [], totals)
    require(value == 4, 'pair-contact leaf score')
    # In the preliminary north chart, these include vertical, horizontal
    # and oblique lines and an ordinary circle. The last two constraints
    # nearly share a supporting plane but have different chart types.
    eps = F(1, 2**24)
    regular = [((1, 0, 13), 13, 1), ((0, 1, 21), 21, 1),
               ((-2, 1, 5), 5, 1), ((0, 0, 1), 0, 1),
               ((0, 1, 21), 21-eps, 1)]
    p = _pole(regular)
    require(dot(p, p) == 1 and all(dot(a, p) != b for a, b, _ in regular),
            'rational pole must avoid every boundary')
    x, y = p[0]/(1-p[2]), p[1]/(1-p[2])
    require(x > 13 and y > max(21, 5+2*x)
            and _pole([regular[3]]) == (0, 0, 1), 'chart line and north shortcuts')
    a, b = Circle(0, 0, 1), Circle(2, 0, 1)
    value, pt, _, labels = check_planar(
        [(a, 1, 0), (a, 2, 0), (a, 0, 1), (b, 3, 0)],
        [[a], [b]], totals)
    r, x, y = tower(pt)
    require(value == 7 and r.sign(ops(r)[1](x, r.value(1))) == 0
            and r.sign(y) == 0 and all(i for i, _ in labels), 'unique tangent optimum')
    outer, inner = Circle(0, 0, 16), Circle(0, 0, 1)
    _, _, counts, _ = check_planar([(outer, 1, 0), (inner, 1, 0)],
                                   [[outer], [inner]], totals)
    require(counts['deepest_split'] >= 2, 'contained circle not split')
    cs = [Circle(0, 0, 4), Circle(2, 0, 4),
          Circle(1, 1, 1), Circle(0, 1, 1)]
    _, _, counts, _ = check_planar([(c, 1, 1 if j == 3 else 0)
                                    for j, c in enumerate(cs)],
                                   [[cs[0]], [cs[1], cs[2]], [cs[3]]], totals)
    for name in ('deepest_split', 'unblocked_joins', 'curved_inward_walls'):
        require(counts[name] >= (2 if name == 'deepest_split' else 1),
                f'noncoaxial fixture missing {name}: {counts}')
    # Four boundaries meet at the origin; repeated x-events and tangencies.
    tied = [Circle(1, 0, 1), Circle(-1, 0, 1),
            Circle(0, 1, 1), Circle(0, -1, 1)]
    check_planar([(c, 1, 0) for c in tied], [tied[:2], tied[2:]], totals)
    z = (0, 0, 0)
    cases = [[z], [z, z, (1, 0, 0)],
             [(-1, 0, 0), (1, 0, 0)],
             [z, (1, 0, 0), (0, 1, 0), (0, 0, 1)],
             [z, (0, 0, -1), (0, 0, 2), (1, 0, 0)]]
    rng = random.Random(20261124)
    cases += [[tuple(F(rng.randint(-3, 3), 2) for _ in range(3))
               for _ in range(4)] for _ in range(2)]
    for points in cases:
        actual, (_, indices) = reduction(points, totals)
        require(actual == oracle(points) and len(indices) == actual,
                 f'3D oracle mismatch: {points}, {actual}')
        total, centre, ids = spatial_solve(points)
        require(total == actual and ids == tuple(i for i, p in enumerate(points) if centre.covers(p))
                and len(ids) == total, 'standalone exact 3D entry point or witness failed')
    empty, origin, ids = spatial_solve([])
    require((empty, ids) == (0, ()) and origin.covers(z), 'standalone empty input')
    print(f'PASS: 6 planar fixtures; {len(cases)} 3D fixtures vs oracle')
    print('PASS: leaf origin, rightmost, both contact branches, tangency and strict sides')
    print(f'PASS: exact returned memberships; actual counters {dict(totals)}')
    print('Supplied schedules only; no asymptotic bound claimed.')


if __name__ == '__main__':
    main()
