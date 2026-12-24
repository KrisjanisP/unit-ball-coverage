#!/usr/bin/env python3
"""Exact drawing fixture for paper/rebuild/cutting.tex (Drawing the sample).

All seven nonempty subsets of unit circles L=(-1,0), R=(1,0), U=(0,1)
inside (-4,4)^2. Event points are rational; other heights can be radicals.
No parent clipping, arbitrary circle inputs, or general theorem is tested.

Python 3.10+; from this directory run:
  python -B check_sample_drawing.py --verbose
  python -B -O check_sample_drawing.py --verbose
Verbose labels: * mark, ! unmarked wall stop (including parent boundary).
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, pairwise, permutations
from math import isqrt
from typing import NamedTuple

CENTER = {"L": (-1, 0), "R": (1, 0), "U": (0, 1)}
ENDS = (Q(-4), Q(4))
BOTTOM, TOP = "bottom", "top"
EXPECTED = {"L": 5, "R": 5, "U": 5, "LR": 8, "LU": 11, "RU": 11, "LRU": 15}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sign(a):
    return (a > 0) - (a < 0)


def one_radical(a, b, r):
    """Sign of a + b sqrt(r), r >= 0. Square only opposite-sign terms."""
    if b == 0 or r == 0:
        return sign(a)
    if a == 0 or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a * a - b * b * r)


@dataclass(frozen=True)
class Height:
    a: Q
    b: int = 0
    r: Q = Q(0)

    def __str__(self):
        if self.r == 0 or self.b == 0:
            return str(self.a)
        if (root := rational_root(self.r)) is not None:
            return str(self.a + self.b * root)
        return f"{self.a}{'+' if self.b > 0 else '-'}sqrt({self.r})"


def compare(h, k):
    """Compare a+b sqrt(r) to c+d sqrt(s) using rationals only."""
    a, b, r = h.a - k.a, h.b, h.r
    s, d = k.r, k.b
    left, right = one_radical(a, b, r), -sign(d) if s else 0
    if left == 0:
        return right
    if right == 0 or left == right:
        return left
    return left * one_radical(a * a + b * b * r - d * d * s, 2 * a * b, r)


def rational_root(r):
    n, d = isqrt(r.numerator), isqrt(r.denominator)
    return Q(n, d) if n * n == r.numerator and d * d == r.denominator else None


def height(g, x):
    if g in (BOTTOM, TOP):
        return Height(ENDS[g == TOP])
    a, b = CENTER[g[0]]
    r = 1 - (x - a) ** 2
    return Height(Q(b), 1 if g[1] == "+" else -1, r) if r >= 0 else None


def marks_for(sample):
    marks = {(Q(a + d), Q(b)) for a, b in map(CENTER.__getitem__, sample) for d in (-1, 1)}
    for ca, cb in combinations(sample, 2):
        a, b = CENTER[ca]
        c, d = CENTER[cb]
        dx, dy = c - a, d - b
        dist2 = dx * dx + dy * dy
        require(dist2 > 0, f"{ca}/{cb}: coincident supports outside fixture scope")
        if dist2 <= 4:
            t = rational_root((1 - Q(dist2, 4)) / dist2)
            require(t is not None, f"{ca}/{cb}: irrational contacts outside fixture scope")
            for orient in (-t, t):
                p = (Q(a + c, 2) - dy * orient, Q(b + d, 2) + dx * orient)
                require(all(ENDS[0] < v < ENDS[1] for v in p), f"{p}: contact outside parent")
                require(all((p[0] - x) ** 2 + (p[1] - y) ** 2 == 1
                            for x, y in (CENTER[ca], CENTER[cb])), f"{p}: not a contact")
                marks.add(p)
    return marks


def levels(graphs, x):
    present = [(h, g) for g in graphs if (h := height(g, x)) is not None]
    rows = []
    for h, g in sorted(present, key=cmp_to_key(lambda p, q: compare(p[0], q[0]))):
        if rows and compare(rows[-1][0], h) == 0:
            rows[-1][1].append(g)
        else:
            rows.append((h, [g]))
    return rows


def finite_gap(graphs, lo, hi, x, *, ignore_zero_third=False, ignore_endpoint_third=False):
    """The paper's closed-interval graph test, independent of drawn walls."""
    if not ENDS[0] < x < ENDS[1]:
        return False
    low, high = height(lo, x), height(hi, x)
    if any(h is None or (h.b and h.r == 0) for h in (low, high)):
        return False
    if compare(low, high) >= 0:
        return False
    if lo != BOTTOM and compare(height(BOTTOM, x), low) >= 0:
        return False
    if hi != TOP and compare(high, height(TOP, x)) >= 0:
        return False
    for g in graphs:
        if g in (lo, hi) or (h := height(g, x)) is None:
            continue
        if ignore_zero_third and h.b and h.r == 0:
            continue
        ends = compare(low, h), compare(h, high)
        if max(ends) < 0 or (not ignore_endpoint_third and max(ends) == 0):
            return False
    return True


def intervals(columns, test, *, intermediates=True):
    return {(l, r) for i, l in enumerate(columns) for j, r in enumerate(columns[i + 1:], i + 1)
            if not test(l) and not test(r) and test((l + r) / 2)
            and (not intermediates or all(test(x) for x in columns[i + 1:j]))}


def graph_faces(edges):
    """Planar graph oracle, with parallel edges and the exterior face excluded."""
    adj = defaultdict(set)
    for a, b in edges:
        require(a != b, f"invalid loop edge at {a}")
        adj[a].add(b)
        adj[b].add(a)
    unseen, components = set(adj), 0
    while unseen:
        todo = [unseen.pop()]
        components += 1
        while todo:
            for w in adj[todo.pop()] & unseen:
                unseen.remove(w)
                todo.append(w)
    v, e = len(adj), len(edges)
    return e - v + components, (v, e, components)


class Drawing(NamedTuple):
    columns: list
    marks: set
    walls: list
    stops: set
    levels: dict
    bands: list
    arcs: dict
    children: set
    faces: int
    veg: tuple


def audit(sample, extra=(), details=False):
    require(isinstance(sample, str) and sample in EXPECTED, f"unknown fixture subset: {sample!r}")
    require(all(c in CENTER and len(CENTER[c]) == 2 and
                all(type(v) is int and ENDS[0] < v - 1 < v + 1 < ENDS[1] for v in CENTER[c])
                for c in sample), f"{sample}: requires integer centers and circles strictly inside parent")
    extra = tuple(extra)
    require(all(type(x) in (int, Q) for x in extra), "extra columns must be integers or Fractions")
    extra = tuple(map(Q, extra))
    branches = tuple(c + s for c in sample for s in "-+")
    graphs = (BOTTOM, *branches, TOP)
    marks = marks_for(sample)
    mark_x = {x for x, _ in marks}
    require(len(extra) == len(set(extra)) and all(ENDS[0] < x < ENDS[1] and x not in mark_x for x in extra),
            f"{sample}: extra columns must be distinct, internal and unmarked")
    columns = sorted(set(ENDS) | mark_x | set(extra))
    col = {x: levels(graphs, x) for x in columns}

    # Materialize marked points and each bounded one-gap wall; no gap predicate here.
    marked = {(x, i) for x, rows in col.items() for i, (h, _) in enumerate(rows)
              if any(x == mx and compare(h, Height(my)) == 0 for mx, my in marks)}
    require(len(marked) == len(marks), f"{sample}: not all marks map to distinct levels")
    walls = [((x, i), (x, i + 1)) for x in columns[1:-1] for i in range(len(col[x]) - 1)
             if (x, i) in marked or (x, i + 1) in marked]
    stops = {v for wall in walls for v in wall} - marked
    corners = {(x, i) for x in ENDS for i in (0, 1)}
    vertices = marked | stops | corners
    paths = {g: sorted(v for v in vertices if g in col[v[0]][v[1]][1]) for g in graphs}
    curves = [edge for g in graphs for edge in pairwise(paths[g])]
    vertical_sides = [((x, 0), (x, 1)) for x in ENDS]
    require(vertices == {v for e in curves + vertical_sides + walls for v in e},
            f"{sample}: drawing vertices differ from edge endpoints")
    face_count, veg = graph_faces(curves + vertical_sides + walls)
    if sample == "LRU":
        require(graph_faces(curves + vertical_sides) == (6, (19, 23, 2)),
                "LRU: pre-wall Euler count changed")

    # Map each strip to consecutive bounds, then actually join across unwalled gaps.
    strips = [levels(graphs, (l + r) / 2) for l, r in pairwise(columns)]
    require(all(len(gs) == 1 for rows in strips for _, gs in rows), f"{sample}: tie inside strip")
    bands = [list(pairwise(gs[0] for _, gs in rows)) for rows in strips]
    incoming, outgoing = {}, {}
    for j, x in enumerate(columns[1:-1], 1):
        for i, ((_, lower), (_, upper)) in enumerate(pairwise(col[x])):
            if ((x, i), (x, i + 1)) in walls:
                continue
            require(len(lower) == len(upper) == 1, f"{sample}: tied bounds at unwalled gap x={x}")
            g, h = lower[0], upper[0]
            require((g, h) in bands[j - 1] and (g, h) in bands[j],
                    f"{sample}: unwalled gap x={x} does not join two bands")
            require((j - 1, g, h) not in outgoing and (j, g, h) not in incoming,
                    f"{sample}: duplicate band continuation at x={x}")
            outgoing[j - 1, g, h] = (j, g, h)
            incoming[j, g, h] = (j - 1, g, h)
    via_walls = set()
    for j, band in enumerate(bands):
        for g, h in band:
            last = (j, g, h)
            if last not in incoming:
                while last in outgoing:
                    last = outgoing[last]
                via_walls.add((columns[j], columns[last[0] + 1], g, h))

    emitted = {(l, r, g, h) for g, h in permutations(graphs, 2)
               for l, r in intervals(columns, lambda x: finite_gap(graphs, g, h, x))}
    require(emitted == via_walls, f"{sample}: finite and drawn children differ: {emitted ^ via_walls}")
    require(len(emitted) == face_count, f"{sample}: child count differs from Euler count")

    # Strict heights and the supporting-circle condition on all open strips
    # and crossed columns, including both branches of a curved side's support.
    for l, r, g, h in emitted:
        for x in (l, r):
            low, high = height(g, x), height(h, x)
            require(low is not None and high is not None and compare(low, high) <= 0,
                    f"{sample}: invalid child endpoint x={x} for {g}/{h}")
        probes = [(a + b) / 2 for a, b in pairwise(columns) if l <= a < b <= r]
        probes += [x for x in columns if l < x < r]
        for x in probes:
            low, high = height(g, x), height(h, x)
            require(low is not None and high is not None and compare(low, high) < 0,
                    f"{sample}: invalid child interior x={x} for {g}/{h}")
            for side in {g, h} & set(branches):
                for other in (side[0] + "-", side[0] + "+"):
                    y = height(other, x)
                    require(y is None or compare(low, y) >= 0 or compare(y, high) >= 0,
                            f"{sample}: supporting circle enters child {g}/{h} at x={x}")

    arcs = {}
    for g in branches:
        forbidden = {x for x, i in marked | stops if g in col[x][i][1]}

        def arc_test(x):
            h = height(g, x)
            return (ENDS[0] < x < ENDS[1] and h is not None and x not in forbidden
                    and compare(height(BOTTOM, x), h) < 0 and compare(h, height(TOP, x)) < 0)

        arcs[g] = drawn = {(l, r) for (l, _), (r, _) in pairwise(paths[g])}
        require(intervals(columns, arc_test) == drawn, f"{sample}: finite and drawn arcs differ for {g}")

    if details:
        print(f"  marks {sorted((str(x), str(y)) for x, y in marks)}")
        for x in columns:
            def label(i):
                h, names = col[x][i]
                kind = "*" if (x, i) in marked else "!" if (x, i) in stops else ""
                return f"{h}:{'/'.join(names)}{kind}"

            print(f"  x={x}: {' '.join(label(i) for i in range(len(col[x])))};"
                  f" walls: {', '.join(f'{col[x][i][0]}..{col[x][i+1][0]}' for (a, i), _ in walls if a == x)}")
        for (l, r), rows in zip(pairwise(columns), strips):
            print(f"  strip ({l},{r}): {' < '.join(gs[0] for _, gs in rows)}")
        for g in branches:
            print(f"  {g} arcs: {', '.join(f'({l},{r})' for (l, _), (r, _) in pairwise(paths[g]))}")
        for l, r, g, h in sorted(emitted):
            print(f"  child ({l},{r}): {g} < {h}")
    return Drawing(columns, marks, walls, stops, col, bands, arcs, emitted, face_count, veg)


def controls(results):
    d = results["LRU"]
    require(d.columns == [-4, -2, -1, 0, 1, 2, 4], "LRU: wrong marked/end columns")
    require(d.marks == {(-2, 0), (-1, 1), (0, 0), (1, 1), (2, 0)}, "LRU: wrong marks")
    for x, interior in (
        (-1, [(-1, ["L-"]), (1, ["L+", "U-", "U+"])]),
        (0, [(0, ["L-", "L+", "R-", "R+", "U-"]), (2, ["U+"])]),
        (1, [(-1, ["R-"]), (1, ["R+", "U-", "U+"])]),
    ):
        rows = d.levels[Q(x)]
        expected = [(-4, [BOTTOM]), *interior, (4, [TOP])]
        require(len(rows) == len(expected) and
                all(compare(h, Height(Q(y))) == 0 and gs == names for (h, gs), (y, names) in zip(rows, expected)),
                f"LRU: wrong exact levels or branch ties at x={x}")
        pairs = [(i, j) for ((a, i), (_, j)) in d.walls if a == x]
        require(pairs == ([(0, 1), (1, 2)] if x == 0 else [(1, 2), (2, 3)]),
                f"LRU: wrong walls at x={x}")
    peak_x, peak_y = Q(0), Q(2)
    require((peak_x, peak_y) not in d.marks and
            any(x == peak_x and compare(d.levels[x][i][0], Height(peak_y)) == 0 for x, i in d.stops),
            "LRU: (0,2) must be an unmarked stop above (0,0)")
    wall_ends = {v for wall in d.walls for v in wall}
    require(wall_ends - d.stops == {(-2, 1), (-1, 2), (0, 1), (1, 2), (2, 1)},
            "LRU: missed or double-counted marks at wall endpoints")
    require(d.stops == {(-2, 0), (-2, 2), (-1, 1), (-1, 3), (0, 0), (0, 2),
                        (1, 1), (1, 3), (2, 0), (2, 2)}, "LRU: missed or double-counted wall endpoints")
    require((-1, 1, "U+", TOP) in d.children, "LRU: gap above the (0,2) stop failed to continue")
    require({(-2, 0, BOTTOM, "L-"), (0, 2, BOTTOM, "R-")} <= d.children,
            "LRU: gaps below the x=-1 or x=1 stops failed to continue")
    # An arc splitter using marks only would wrongly keep U+ in one piece.
    require(intervals(d.columns, lambda x: -1 < x < 1) == {(-1, 1)}, "LRU: marks-only arc control failed")
    require(d.arcs["U+"] == {(-1, 0), (0, 1)}, "LRU: U+ was not split at the unmarked stop")
    require(sum(map(len, d.arcs.values())) == 12 and len(d.walls) == 10 and d.veg == (19, 33, 1),
            "LRU: wall/arc/Euler accounting changed")
    require(sum(map(len, d.bands)) == 18 and len(d.children) == 15, "LRU: strip slicing control failed")
    full_graphs = (BOTTOM, "L-", "L+", "R-", "R+", "U-", "U+", TOP)
    require(finite_gap(full_graphs, "U+", TOP, Q(0)) and finite_gap(full_graphs, BOTTOM, "L-", Q(-1)),
            "LRU: finite gap test wrongly rejected continuation at an unmarked stop")
    require(not finite_gap(full_graphs, "U-", "L+", Q(0)), "LRU: equal-height bounds accepted")
    require(not finite_gap(full_graphs, "L-", "L+", Q(-1)) and
            finite_gap(full_graphs, "L-", "L+", Q(-1), ignore_endpoint_third=True),
            "LRU: closed-endpoint tie control failed")
    lr_graphs = (BOTTOM, "L-", "L+", "R-", "R+", TOP)
    require(not finite_gap(lr_graphs, BOTTOM, TOP, Q(0)) and
            finite_gap(lr_graphs, BOTTOM, TOP, Q(0), ignore_zero_third=True),
            "LR: zero-radicand third-graph control failed")
    l_graphs = (BOTTOM, "L-", "L+", TOP)

    def l_test(x):
        return finite_gap(l_graphs, BOTTOM, TOP, x)

    false_bridge = (-2, 4)
    require(false_bridge in intervals(results["L"].columns, l_test, intermediates=False) and
            false_bridge not in intervals(results["L"].columns, l_test) and not l_test(Q(0)),
            "L: intervening-column control failed")
    print("LRU: x=-1,0,1 levels and walls checked; (0,0)* -> (0,2)!; U+ < top continues on (-1,1).")
    print("LRU: 5 merged marks, 10 unmarked stops (3 interior), 12 sampled arc pieces.")
    print("Controls passed: column slicing, unmarked wall stops, closed endpoint ties, "
          "zero-radicand third graphs, skipped intervening columns.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", "--details", action="store_true",
                        help="print levels, walls, branch intervals and children")
    args = parser.parse_args()
    require(compare(Height(Q(0), 1, Q(4)), Height(Q(1), 1, Q(1))) == 0, "radical comparison: equality")
    require(compare(Height(Q(1), 1, Q(2)), Height(Q(0), 1, Q(5))) > 0, "radical comparison: greater")
    require(compare(Height(Q(1), 1, Q(2)), Height(Q(0), 1, Q(6))) < 0, "radical comparison: less")
    results = {}
    extras = tuple(Q(t, 2) for t in (-6, -3, -1, 1, 3, 6))
    for sample, count in EXPECTED.items():
        print(f"{sample}:")
        d = results[sample] = audit(sample, details=args.verbose)
        require(d.faces == count, f"{sample}: expected {count} faces, got {d.faces}")
        expanded = audit(sample, extra=extras)
        require(expanded.columns == sorted(set(d.columns) | set(extras)), f"{sample}: missing extra columns")
        for field in ("marks", "walls", "stops", "arcs", "children", "faces", "veg"):
            require(getattr(d, field) == getattr(expanded, field), f"{sample}: extra columns changed {field}")
        v, e, c = d.veg
        print(f"  columns={','.join(map(str, d.columns))} marks={len(d.marks)} walls={len(d.walls)}"
               f" bands={sum(map(len, d.bands))} children=Euler={d.faces} V/E/C={v}/{e}/{c}")
    controls(results)
    print("All seven samples also invariant under six extra unmarked columns.")


if __name__ == "__main__":
    main()
