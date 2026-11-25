"""Finite full-target optimum audit using exact integer grid brackets.

This is not an oracle or a proof for arbitrary real instances. Floors occur
only here, after the actual rational reduction has produced its target sites.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.rational_affine_lens import reduce_affine, recover_hyperplane


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1 if j % 2 else 1) * a[0][j] *
               det([row[:j] + row[j+1:] for row in a[1:]])
               for j in range(len(a)))


def centers(points, d):
    """Circumcenters of all affinely independent supports, as (num, den)."""
    for size in range(1, min(d + 1, len(points)) + 1):
        for support in combinations(points, size):
            p = support[0]
            vectors = [tuple(b - a for a, b in zip(p, q))
                       for q in support[1:]]
            gram = [[sum(x*y for x, y in zip(u, v)) for v in vectors]
                    for u in vectors]
            denominator = 2 * det(gram)
            if not denominator:
                continue
            rhs = [sum(x*x for x in v) for v in vectors]
            coefficients = [
                det([[rhs[i] if j == k else gram[i][j]
                      for j in range(len(vectors))]
                     for i in range(len(vectors))])
                for k in range(len(vectors))
            ]
            numerator = tuple(denominator*p[j] +
                              sum(coefficients[k]*vectors[k][j]
                                  for k in range(len(vectors)))
                              for j in range(d))
            yield numerator, denominator


def bracket_optima(labels, d, scale):
    # Deduplicating support sites is safe; retain every label in the scan.
    sites = tuple(dict.fromkeys(labels))
    best = [-1, -1]
    best_labels = [None, None]
    radii = (scale - d, scale + d)
    for center, den in centers(sites, d):
        limits = [(r*den)**2 for r in radii]
        covered = [[], []]
        for i, point in enumerate(labels):
            distance = sum((den*x - y)**2 for x, y in zip(point, center))
            for k in range(2):
                if distance <= limits[k]:
                    covered[k].append(i)
        for k in range(2):
            if len(covered[k]) > best[k]:
                best[k] = len(covered[k])
                best_labels[k] = tuple(covered[k])
    return best, best_labels


def hyperplane(points):
    """A nonzero homogeneous normal for the original rows, or None at full rank."""
    if not points:
        raise ValueError('nonempty source subset required')
    rows = [list(map(Fraction, p)) + [Fraction(1)] for p in points]
    width = len(rows[0])
    pivots = []
    for col in range(width):
        j = len(pivots)
        i = next((i for i in range(j, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[j], rows[i] = rows[i], rows[j]
        pivot = rows[j][col]
        rows[j] = [v/pivot for v in rows[j]]
        for i in range(len(rows)):
            if i != j:
                a = rows[i][col]
                rows[i] = [v-a*w for v, w in zip(rows[i], rows[j])]
        pivots.append(col)
    if len(pivots) == width:
        return None
    free = next(c for c in range(width) if c not in pivots)
    normal = [Fraction(0)] * width
    normal[free] = Fraction(1)
    for j, p in enumerate(pivots):
        normal[p] = -rows[j][free]
    require(any(normal[:-1]), 'nonzero spatial normal')
    return normal


def audit(points, expected):
    d = len(points[0])
    instance = reduce_affine(points, Fraction)
    scale = 64 * (d + 1) * instance.L**2
    targets = tuple(p for pair in instance.pairs for p in pair)
    if len(set(points)) == len(points):
        require(len(set(targets)) == 2 * len(points), 'distinct-point target promise')
    labels = tuple(tuple((scale*x).numerator // (scale*x).denominator
                         for x in p) for p in targets)
    # Each coordinate displacement is in [0,1); its Euclidean norm is < D.
    best, covered = bracket_optima(labels, d, scale)
    require(best[0] == best[1] == expected,
            f'{points}: bracket {best}, expected {expected}')
    # The lower-radius witness covers these original labels at radius one.
    # Verify the reported doubled labels from that witness, retaining repeats.
    selected = set(covered[0])
    doubled = tuple(i for i in range(len(points))
                    if 2*i in selected and 2*i+1 in selected)
    require(len(selected) == expected, 'recovered label count')
    h = next(k for k in range(len(points), 0, -1)
             if any(hyperplane(subset) is not None for subset in combinations(points, k)))
    require(len(doubled) == h == expected-len(points), 'exact source optimum')
    require(all(2*i in selected or 2*i+1 in selected for i in range(len(points))),
            'no source pair may be missed at optimum')
    normal = hyperplane([points[i] for i in doubled])
    require(normal is not None, 'the whole doubled set must fit one hyperplane')
    recovered = tuple(i for i, p in enumerate(points)
                      if sum(v*x for v, x in zip(normal, p)) + normal[-1] == 0)
    require(recovered == doubled, 'maximizing hyperplane and original indices')
    a, b, source_ids = recover_hyperplane(points, covered[0])
    require(any(a) and source_ids == doubled == tuple(i for i, p in enumerate(points)
            if sum(v*x for v, x in zip(a, p)) == b), 'reduction API recovery')
    print(f'PASS D={d} n={len(points)} target={expected} '
          f'threshold={instance.threshold} doubled={doubled}', flush=True)


def main():
    normal, _, ids = recover_hyperplane([], [], dimension=3)
    require(reduce_affine([], dimension=3).pairs == () and
            len(normal) == 3 and any(normal) and ids == (), 'empty-input proper hyperplane')
    cases = [
        ([(0, 0)], 2),
        ([(0, 0), (1, 0)], 4),
        ([(0, 0), (1, 0), (0, 1)], 5),
        ([(0, 0), (1, 0), (2, 0), (0, 1)], 7),
        ([(0, 0), (0, 0), (1, 0), (0, 1)], 7),
        ([(0, 0), (1, 0), (0, 1), (1, 1)], 6),
        ([(0, 0)]*4, 8),
        ([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)], 7),
        ([(0, 0, 0)]*2 + [(1, 0, 0), (0, 1, 0), (0, 0, 1)], 9),
        ([(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)], 8),
        ([(0, 0, 0)]*4, 8),
    ]
    for points, expected in cases:
        audit(points, expected)
    print(f'PASS {len(cases)} exact full-target optimum brackets (Fraction)')


if __name__ == '__main__':
    main()
