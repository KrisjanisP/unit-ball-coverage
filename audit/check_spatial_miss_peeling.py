"""Exact finite control of miss-budget peeling in R^3, not a runtime bound.

Run: python3 -B audit/check_spatial_miss_peeling.py (also under -O).
The subset and pair oracles here are exponential/candidate enumerations, not
implementations of the fast black boxes used in the algorithm's analysis.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from time import perf_counter
import random

from check_cubic_anchor_reduction import Q, covered, dot, add, sub, mul, require


def linear(a, b):
    """Rational nonsingular square solve, or None for a singular system."""
    n = len(b)
    m = [list(map(F, row)) + [F(x)] for row, x in zip(a, b)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if m[i][j]), None)
        if pivot is None:
            return None
        m[j], m[pivot] = m[pivot], m[j]
        t = m[j][j]
        m[j] = [x/t for x in m[j]]
        for i in range(n):
            if i != j:
                t = m[i][j]
                m[i] = [x-t*y for x, y in zip(m[i], m[j])]
    return [row[-1] for row in m]


def affine_closest(points, target):
    """Orthogonal projection to an affine hull, with barycentric weights."""
    base = points[0]
    v = [sub(p, base) for p in points[1:]]
    t = linear([[dot(x, y) for y in v] for x in v],
               [dot(x, sub(target, base)) for x in v])
    if t is None:
        return None
    return add(base, tuple(sum((t[i]*v[i][j] for i in range(len(v))), F(0))
                           for j in range(3))), [1-sum(t), *t]


def miniball(points):
    """Independent exact all-support minimum enclosing ball, rational data."""
    if not points:
        return (F(0),)*3, F(0)
    best = None
    for size in range(1, min(4, len(points))+1):
        for support in combinations(points, size):
            base = support[0]
            v = [sub(p, base) for p in support[1:]]
            t = linear([[dot(x, y) for y in v] for x in v],
                       [dot(x, x)/2 for x in v])
            if t is None:
                continue
            c = add(base, tuple(sum((t[i]*v[i][j] for i in range(len(v))), F(0))
                                for j in range(3)))
            r = dot(sub(c, base), sub(c, base))
            if (best is None or r < best[1]) and all(dot(sub(c, p), sub(c, p)) <= r for p in points):
                best = c, r
    require(best is not None, 'minimum ball support missing')
    return best


def closest(points):
    """Closest hull vector, by all affinely independent simplex faces."""
    best = None
    zero = (F(0),)*3
    for size in range(1, min(4, len(points))+1):
        for face in combinations(points, size):
            result = affine_closest(face, zero)
            if result is None:
                continue
            c, weights = result
            if min(weights) < 0:
                continue
            norm = dot(c, c)
            if best is None or norm < best[1]:
                best = c, norm
    require(best is not None, 'closest hull face missing')
    c, norm = best
    require(all(dot(c, p) >= norm for p in points), 'hull projection certificate')
    return best


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def pair_oracle(points, i, j):
    """Max on two unit-sphere intersection: endpoints of restricted arcs.

    A nonconstant linear restriction on a circle changes truth only at its
    boundary intersections; an endpoint weakly improves either adjacent open
    cell. If there are no endpoints, any of the two reference points suffices.
    """
    p, q = points[i], points[j]
    v = sub(q, p)
    z = dot(v, v)
    if not z or z > 4:
        return None
    mid = mul(F(1, 2), add(p, q))
    r2 = 1-z/4
    if not r2:
        candidates = [tuple(Q(x) for x in mid)]
    else:
        axis = next(e for e in ((F(1),F(0),F(0)), (F(0),F(1),F(0))) if dot(cross(v, e), cross(v, e)))
        w = cross(v, axis)
        candidates = [tuple(Q(mid[t], s*w[t], r2/dot(w, w)) for t in range(3)) for s in (-1, 1)]
        for h in points:
            u = sub(h, p)
            # dot(center-mid,u) = (|h|^2-|p|^2)/2-dot(mid,u)
            rhs = (dot(h, h)-dot(p, p))/2-dot(mid, u)
            proj = sub(u, mul(dot(u, v)/z, v))
            zz = dot(proj, proj)
            if not zz:
                continue
            foot = mul(rhs/zz, proj)
            rem = r2-dot(foot, foot)
            if rem < 0:
                continue
            tangent = cross(v, proj)
            base = add(mid, foot)
            candidates.extend(tuple(Q(base[t], s*tangent[t], rem/dot(tangent, tangent)) for t in range(3))
                              for s in ((1,) if not rem else (-1, 1)))
    best = None
    for num in candidates:
        for anchor in (p, q):
            delta = sub(num, anchor)
            require((dot(delta, delta)-1).sign() == 0, 'pair candidate off equality circle')
        ids = covered(points, num, Q(1))
        if best is None or len(ids) > len(best[1]):
            best = (num, ids)
    require(i in best[1] and j in best[1], 'pair witness not on both spheres')
    return best


def local_feasible(points, p, indices):
    vectors = []
    for i in indices:
        v = sub(points[i], p)
        z = dot(v, v)
        if z:
            vectors.append(mul(2/z, v))
    if not vectors:
        return (F(1), F(0), F(0))
    c, norm = closest(vectors)
    if norm < 1:
        return None
    # c/|c| is a feasible unit direction; store a quadratic witness.
    return tuple(Q(0, x, 1/norm) for x in c)


def obstruction(indices, feasible):
    for size in range(1, min(4, len(indices))+1):
        for part in combinations(indices, size):
            if feasible(part) is None:
                return part
    return None


def solve(points, stats):
    """Single-pass unknown-k algorithm; no budget or optimum on entry."""
    remaining = list(range(len(points)))
    while True:
        def global_feasible(ids):
            c, r = miniball([points[i] for i in ids])
            return c if r <= 1 else None
        obs = obstruction(remaining, global_feasible)
        if obs is None:
            base = global_feasible(remaining)
            break
        stats['global_peels'] += 1
        remaining = [i for i in remaining if i not in obs]
    num = tuple(Q(x) for x in base)
    labels = covered(points, num, Q(1))
    first = [i for i in range(len(points)) if i not in labels]
    b = len(first)
    stats['first_sizes'].append(b)
    best = num, labels
    for i in first:
        remaining = [j for j in range(len(points)) if j != i and points[j] != points[i]]
        peels = 0
        while True:
            obs = obstruction(remaining, lambda ids: local_feasible(points, points[i], ids))
            if obs is None:
                direction = local_feasible(points, points[i], remaining)
                break
            stats['local_peels'] += 1
            peels += 1
            if peels > b:
                stats['local_reject'] += 1
                break
            remaining = [j for j in remaining if j not in obs]
        if peels > b:
            continue
        num = add(points[i], direction)
        labels = covered(points, num, Q(1))
        second = [j for j in range(len(points)) if j not in labels]
        stats['second_sizes'].append(len(second))
        if len(labels) > len(best[1]):
            stats['direction_improvements'] += 1
            best = num, labels
        for j in second:
            stats['pair_calls'] += 1
            candidate = pair_oracle(points, i, j)
            if candidate is not None and len(candidate[1]) > len(best[1]):
                stats['pair_improvements'] += 1
                best = candidate
    return best, b


def oracle(points):
    for size in range(len(points), -1, -1):
        for ids in combinations(range(len(points)), size):
            if miniball([points[i] for i in ids])[1] <= 1:
                return size
    raise AssertionError('empty subset')


def main():
    start = perf_counter()
    z = (0,0,0)
    cases = [[], [z], [z,z,(2,0,0)], [(-1,0,0),(1,0,0),(0,1,0),(0,-1,0)],
             [z,(2,0,0),(-2,0,0)], [z,(3,0,0),(6,0,0)],
             [z,(2,0,0),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1)],
              [z,(1,0,0),(0,1,0),(0,0,1),(3,0,0)]]
    # Retained from seed 731. A pair-circle search strictly improves the
    # running incumbent in this order, before any later sphere is considered.
    pair_improves = [z, (0,2,0), (-2,1,0), (2,-1,0), (1,-1,0), (1,0,-1)]
    cases.append(pair_improves)
    rng = random.Random(20261129)
    for _ in range(12):
        cases.append([tuple(F(rng.randint(-3,3), 2) for _ in range(3)) for _ in range(5)])
    stats = Counter()
    stats['pair_improvements'] = 0
    stats['first_sizes'] = []
    stats['second_sizes'] = []
    misses = Counter()
    for raw in cases:
        points = [tuple(map(F, p)) for p in raw]
        optimum = oracle(points)
        k = len(points)-optimum
        misses[k] += 1
        prior_pair_improvements = stats['pair_improvements']
        (num, ids), b = solve(points, stats)
        require(k <= b <= 4*k, ('reference budget', raw, b, k))
        require(ids == covered(points, num, Q(1)), 'witness labels')
        require(len(ids) == optimum, ('wrong score', raw, optimum, len(ids)))
        if raw is pair_improves:
            require(stats['pair_improvements'] > prior_pair_improvements and
                    len(ids) == 3, 'expected a strict improvement from a pair')
    require(all(misses[k] for k in (0,1,2)), ('missing k fixtures', misses))
    antipodes = [tuple(map(F, p)) for p in [z, (2,0,0), (-2,0,0)]]
    require(local_feasible(antipodes, antipodes[0], [1, 2]) is None,
            'antipodal singleton caps must be disjoint')
    tangent = pair_oracle(antipodes, 0, 1)
    require(tangent is not None and tangent[1] == [0, 1], 'tangent pair singleton')
    # On the pair circle of radius 4/5, one arc starts, one ends, and an
    # isolated site is covered only at the same angle. The adjacent sample
    # directions are rational unit vectors on opposite sides of the event.
    r = F(4, 5)
    ties = [(F(0), F(0), -F(3, 5)), (F(0), F(0), F(3, 5)),
            (r, F(1), F(0)), (r, F(-1), F(0)), (F(9, 5), F(0), F(0))]
    def pair_score(direction):
        return covered(ties, tuple(Q(x) for x in (r*direction[0], r*direction[1], F(0))), Q(1))
    require(pair_score((1, 0)) == list(range(5)) and
            pair_score((F(99, 101), F(20, 101))) == [0, 1, 2] and
            pair_score((F(99, 101), -F(20, 101))) == [0, 1, 3],
            'closed tie versus adjacent gap scores')
    require(pair_oracle(ties, 0, 1)[1] == list(range(5)), 'tied pair-circle winner')
    # Valid choices of both references can all miss the optimum. The triple
    # is globally infeasible but every pair fits. On either missed anchor the
    # other two caps are individually nonempty and have empty intersection.
    refs = [tuple(map(F, p)) for p in [z, (2,0,0), (1,F(3,2),0)]]
    require(miniball(refs)[1] > 1 and
            all(miniball(s)[1] <= 1 for s in combinations(refs, 2)),
            'expected a minimal three-site obstruction')
    require(covered(refs, tuple(map(Q, refs[0])), Q(1)) == [0], 'global reference')
    for i in (1, 2):
        others = [j for j in range(3) if j != i]
        require(local_feasible(refs, refs[i], others) is None and
                all(local_feasible(refs, refs[i], [j]) is not None for j in others),
                'expected a minimal cap pair obstruction')
        north = tuple(map(Q, add(refs[i], (0, 0, 1))))
        require(covered(refs, north, Q(1)) == [i], 'local reference')
    require(pair_oracle(refs, 1, 0)[1] == [0, 1] and oracle(refs) == 2,
            'pair search must recover missing reference-only optimum')
    signs = [(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)]
    tetra = [tuple(F(x, 3) for x in v) for v in signs]
    inverted = [tuple(F(2*x) for x in v) for v in signs]
    require(closest(inverted)[1] == 0, 'origin in solid tetrahedron')
    require(all(closest(face)[1] > 1 for face in combinations(inverted, 3)),
            'tetrahedron boundary must stay outside unit ball')
    require(local_feasible([tuple(map(F, z)), *tetra], tuple(map(F, z)), range(1,5)) is None,
            'solid hull obstruction must be infeasible')
    require(stats['local_reject'] and stats['pair_calls'] and stats['direction_improvements'],
            'missing rejection, pair, or reference-improvement control')
    first = stats.pop('first_sizes')
    second = stats.pop('second_sizes')
    print(f'PASS {len(cases)} cases, miss histogram {dict(misses)}, {perf_counter()-start:.3f}s')
    print(f'anchor counts: first min/max {min(first)}/{max(first)}; second min/max {min(second)}/{max(second)}')
    print(f'counts: {dict(stats)}')
    print('PASS empty input, antipodal and tangent caps, solid-hull tetrahedron')
    print('PASS pair circle: start + end + singleton, event score 5; adjacent samples 3/3')
    print('PASS three-site obstruction: valid global and local references score 1; pair search attains 2')
    print('Finite exact control only: enumerative oracles are not timed black-box implementations.')


if __name__ == '__main__':
    main()
