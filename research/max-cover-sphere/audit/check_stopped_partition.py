"""Check ownership of every fibre stratum on small exact stopped-wall splits."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, groupby
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_column_exact import Circle, X, between, constant_y, contacts, extrema, height, member_sign
from stopped_circle_depth import Cell, Graph, _subdivide


def unique(items):
    return [x for x, _ in groupby(sorted(items))]


def check(parent, selected, bound, totals):
    stats = Counter()
    children, arcs, walls, vertices = _subdivide(parent, selected, bound, stats)
    # Independent abscissae from the defining curves, not the returned cells.
    # Reuse the representation of any actual wall/vertex at an equal column
    # so height comparisons are made in exactly one base quadratic field.
    source_xs = [x for x, _ in vertices] + [x for x, _, _ in walls]
    cs = list(dict.fromkeys([*selected, *(g.circle for g in (parent.low, parent.high)
                                         if g.circle is not None)]))
    critical = [x for c in cs for x in extrema(c)]
    critical += [x for a, b in combinations(cs, 2) for x in contacts(a, b)]
    xs = [parent.start, *unique(x for x in [*source_xs, *critical] if parent.start < x < parent.end), parent.end]
    probes = [*xs[1:-1], *(X(between(a, b, bound)) for a, b in zip(xs, xs[1:]))]
    for x in probes:
        lo, hi = parent.low.at(x), parent.high.at(x)
        ys = [y for c in cs for s in (-1, 1) if (y := height(c, s, x)) is not None and lo < y < hi]
        ys = [lo, *unique(ys), hi]
        probe_ys = [*ys[1:-1], *(constant_y(x, between(a, b, bound)) for a, b in zip(ys, ys[1:]))]
        for y in probe_ys:
            child = sum(t.start < x < t.end and t.low.at(x) < y < t.high.at(x) for t in children)
            arc = sum(l < x < r and g.at(x) == y for g, l, r in arcs)
            wall = sum(z == x and l < y < r for z, l, r in walls)
            vertex = sum(z == x and w == y for z, w in vertices)
            if child + arc + wall + vertex != 1:
                raise RuntimeError(f"nonunique or missing owner {(x, y)}: {(child, arc, wall, vertex)}")
            if child and any(member_sign(c, x, y) == 0 for c in selected):
                raise RuntimeError("sampled circle in open child")
            totals['child'] += child
            totals['arc'] += arc
            totals['wall'] += wall
            totals['vertex'] += vertex
    totals['splits'] += 1
    totals['joins'] += stats['unblocked_joins']
    totals['curved_walls'] += stats['curved_inward_walls']


def main():
    k = F(32)
    root = Cell(X(-k), X(k), Graph(None, 0, -k), Graph(None, 0, k))
    curved = Cell(X(-5), X(5), Graph(Circle(0, 0, 25), 1), Graph(None, 0, k))
    t = Counter()
    check(curved, [Circle(0, 4, 9)], k, t)  # two clipping endpoints on a curved side
    catalog = [Circle(0, 0, 1), Circle(2, 0, 1), Circle(1, 1, 1),
               Circle(1, -1, 1), Circle(F(3, 4), F(1, 3), F(3, 2))]
    for group in combinations(catalog, 3):
        check(root, list(group), k, t)
    for shift in (-1, 0, 1):
        check(root, [Circle(0, 0, 1), Circle(2 + F(shift, 2**48), 0, 1)], k, t)
    if not all(t[s] for s in ('child', 'arc', 'wall', 'vertex', 'joins', 'curved_walls')):
        raise RuntimeError("ownership controls did not exercise every stratum")
    print("PASS: unique owners and empty open children on every probed fibre stratum:", dict(t))


if __name__ == '__main__':
    main()
