#!/usr/bin/env python3
"""Finite exact geometric control for streaming all labelled pair windows.

Inputs below are synthetic rationals in unit-radius normalization. Each case
uses common integer units 1/D. The streamer does not expand the pair menu;
the reference and other audit checks do. Python heap, indexing and counters
are diagnostic, not an implementation of a machine model or a timing test.
"""

from bisect import bisect_right
from collections import Counter, deque
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations, groupby, product, zip_longest
from math import lcm
from random import Random
from typing import NamedTuple

from check_unpaired import candidates, centre_dist2, norm2, proximity


SEEDS = (0, 1729, 20261222)
SIZES = (8, 16, 32, 64, 96, 128)


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def integer_units(p, q):
    d = lcm(*(x.denominator for cloud in (p, q) for v in cloud.values() for x in v))

    def clear(cloud):
        return {i: tuple(x.numerator * (d // x.denominator) for x in v)
                for i, v in cloud.items()}

    return clear(p), clear(q), d


class Node(NamedTuple):
    base: int
    children: tuple = ()
    label: int | None = None


def snapped_trie(q, d):
    snapped = {j: [] for j in q}
    for axis in range(3):
        base = None
        for value, j in sorted((v[axis], j) for j, v in q.items()):
            if base is None or value > base + d:
                base = value
            snapped[j].append(base)

    def build(rows, axis):
        nodes = []
        for base, group in groupby(rows, key=lambda row: row[axis]):
            if axis == 2:
                first = next(group)
                require(next(group, None) is None, "non-singleton trie tip", first)
                nodes.append(Node(base, label=first[3]))
            else:
                nodes.append(Node(base, build(group, axis + 1)))
        return tuple(nodes)

    return build(sorted((*v, j) for j, v in snapped.items()), 0)


def stream_windows(p, root, d, counts, mutation=None):
    """Depth first, with one deque and at most one head per stream per frame."""
    def visit(streams, axis, path):
        c = counts[axis]
        c["streams"] += len(streams)
        c["peak_streams"] = max(c["peak_streams"], len(streams))
        heap, keep = [], deque()

        def push(s, at):
            i, nodes = streams[s]
            if at < len(nodes):
                node = nodes[at]
                # Final ties use the original pair label, not a position.
                tie = node.label if axis == 2 else s
                heappush(heap, (node.base - p[i][axis], i, tie, s, at))
                c["push"] += 1
                c["peak_heads"] = max(c["peak_heads"], len(heap))

        def first_key():
            c["peek"] += 1
            return heap[0][0]

        for s in range(len(streams)):
            push(s, 0)
        while heap or keep:
            if mutation == "drop-overlap" and not heap:
                break
            a = keep[0][0] if keep else first_key()
            hi = a + 6 * d
            while heap:
                key = first_key()
                if key > hi or (mutation == "strict-load" and key == hi):
                    break
                key, i, _, s, at = heappop(heap)
                c["pop"] += 1
                keep.append((key, i, streams[s][1][at]))
                push(s, at + 1)

            c["windows"] += 1
            c["visits"] += len(keep)
            c["peak_deque"] = max(c["peak_deque"], len(keep))
            window = (*path, a)
            if axis == 2:
                yield window, tuple((i, node.label) for _, i, node in keep)
            else:
                yield from visit(tuple((i, node.children) for _, i, node in keep),
                                 axis + 1, window)

            cut = a + 3 * d
            while keep and (keep[0][0] < cut or
                            (keep[0][0] == cut and mutation != "strict-remove")):
                keep.popleft()
                c["remove"] += 1

    yield from visit(tuple((i, root) for i in p), 0, ())


def expanded_menu(p, q, d):
    # Independent reference snap: rank jumps over each closed unit group,
    # then recover a point's bin by predecessor lookup in the anchor list.
    anchors = []
    for axis in range(3):
        values = sorted({v[axis] for v in q.values()})
        bases, rank = [], 0
        while rank < len(values):
            bases.append(values[rank])
            rank = bisect_right(values, values[rank] + d, lo=rank)
        anchors.append(bases)
    snapped = {j: tuple(b[bisect_right(b, x) - 1] for b, x in zip(anchors, v))
               for j, v in q.items()}
    exact, menu = {}, []
    for i, source in p.items():
        for j, target in q.items():
            label = (i, j)
            exact[label] = tuple(x - y for x, y in zip(target, source))
            key = tuple(x - y for x, y in zip(snapped[j], source))
            require(all(0 <= x - y <= d for x, y in zip(exact[label], key)),
                    "snap shift", label, exact[label], key)
            menu.append((key, label))
    return exact, menu


def expanded_windows(menu, d, spans, axis=0, path=()):
    # Use flat pair records at every level, including equal keys. Neither
    # streams, trie compression, overlap state nor the production snap is used.
    rows = sorted(menu, key=lambda row: (row[0][axis], row[1]))
    keys = [key[axis] for key, _ in rows]
    lo = 0
    while lo < len(keys):
        a = keys[lo]
        hi = bisect_right(keys, a + 6 * d, lo=lo)
        step = bisect_right(keys, a + 3 * d, lo=lo)
        # Every key-anchored closed width-3 interval assigned to this start
        # fits here. This checks all such intervals by monotonicity of the
        # rightmost interval. Original width 2 implies snapped width <=3;
        # applying this check recursively covers every original width-2 set.
        end = bisect_right(keys, keys[step - 1] + 3 * d, lo=step - 1)
        require(end <= hi, "lost snapped span", path, axis, a, end, hi)
        spans[axis] += step - lo
        window = (*path, a)
        if axis == 2:
            yield window, tuple(label for _, label in rows[lo:hi])
        else:
            yield from expanded_windows(rows[lo:hi], d, spans, axis + 1, window)
        lo = step


def bit_masks(labels, points, d):
    # Direct small-case cross-check using unsnapped points. Every width-2
    # set is contained in the intersection of three intervals anchored at
    # actual coordinates, with each anchor its minimum on that axis.
    coordinate_masks = []
    for axis in range(3):
        values = [points[label][axis] for label in labels]
        coordinate_masks.append({
            sum(1 << i for i, x in enumerate(values) if lo <= x <= lo + 2 * d)
            for lo in set(values)
        })
    xy = {x & y for x in coordinate_masks[0] for y in coordinate_masks[1]} - {0}
    return {m & z for m in xy for z in coordinate_masks[2]} - {0}


def line_depth(points, axis, d):
    values = sorted(v[axis] for v in points)
    return max((bisect_right(values, lo + 2 * d) - i
                for i, lo in enumerate(values)), default=0)


def ball_depth(points, d):
    # Existing exact active-support MEB oracle; recompute candidates for each
    # restricted leaf, rather than sharing the full menu's winning centre.
    graph, _, _, _ = proximity(points, d)
    centres = candidates(points, d, graph)
    return max(sum(centre_dist2(c, v) <= (c[1] * d)**2 for v in points)
               for c in centres)


def check_resources(counts, n):
    require(counts[0]["streams"] == n, "root streams", n, counts)
    for axis, c in enumerate(counts):
        nums = (axis + 1, n, c)
        # A closed width-6 interval holds at most six bases of a given
        # stream, since consecutive bases differ by strictly more than one.
        # Count window records separately from the additional heap heads.
        require(c["peak_heads"] <= c["peak_streams"] <= 6**axis * n, "peak streams", *nums)
        require(c["peak_deque"] <= 6**(axis + 1) * n, "peak window records", *nums)
        require(c["streams"] <= c["pop"] <= 2**axis * n*n, "loads", *nums)
        require(c["push"] == c["pop"] == c["remove"], "merge accounting", *nums)
        require(c["windows"] <= c["pop"] and c["peek"] <= 3*c["pop"],
                "heap head visits", *nums)
        require(c["visits"] <= 2*c["pop"], "window visits", *nums)
        if axis < 2:
            require(c["visits"] == counts[axis + 1]["streams"], "child streams", *nums)
    require(sum(c["pop"] for c in counts) <= 7*n*n, "total loads", n, counts)
    require(sum(c["push"] + c["pop"] + c["peek"] for c in counts) <= 35*n*n,
            "total heap visits (not comparisons)", n, counts)
    require(sum(c["visits"] for c in counts) <= 14*n*n, "total window visits", n, counts)


def audit(p, q, family, stats, *, line=None, spatial=False, trace=False):
    p, q, d = integer_units(p, q)
    n = len(p)
    context = (family, n, tuple(p.items()), tuple(q.items()), d)
    require(n == len(q), "unequal cloud sizes", *context)
    for cloud in (p, q):
        require(all(norm2(a, b) > 4*d*d for a, b in combinations(cloud.values(), 2)),
                "internal separation", *context)
    if line is not None:
        require(all(len({v[k] for v in cloud.values()}) <= 1
                    for cloud in (p, q) for k in range(3) if k != line),
                "line oracle requires parallel axis lines", *context)
    exact, menu = expanded_menu(p, q, d)
    root = snapped_trie(q, d)
    counts = [Counter() for _ in range(3)]
    spans = Counter()
    actual = stream_windows(p, root, d, counts)
    expected = expanded_windows(menu, d, spans)
    mult, saved, masks = Counter(), [], set()
    labels = sorted(exact)
    bits = {label: 1 << i for i, label in enumerate(labels)} if n <= 5 else None
    deepest, side = 0, 0

    def depth(points):
        return line_depth(points, line, d) if line is not None else ball_depth(points, d)

    for a, b in zip_longest(actual, expected):
        require(a == b, "expanded leaf/order mismatch", a, b, *context)
        _, leaf = a
        require(leaf and len(set(leaf)) == len(leaf), "duplicate/empty leaf", a, *context)
        mult.update(leaf)
        points = [exact[label] for label in leaf]
        width = max(max(v) - min(v) for v in zip(*points))
        require(width <= 7*d, "leaf side", a, width, *context)
        side = max(side, width)
        if bits is not None:
            masks.add(sum(bits[label] for label in leaf))
        if line is not None or spatial:
            deepest = max(deepest, depth(points))
        if trace:
            saved.append(a)
    if line is not None or spatial:
        require(deepest == depth(list(exact.values())), "global/local optimum", deepest, *context)
    require(mult.keys() == exact.keys(), "missing original pair label", *context)
    maximum = max(mult.values(), default=0)
    require(maximum <= 8, "leaf multiplicity", maximum, *context)
    check_resources(counts, n)
    boxes = bit_masks(labels, exact, d) if bits is not None else ()
    for mask in boxes:
        require(any(leaf & mask == mask for leaf in masks), "lost original box", mask, *context)

    s = stats[family]
    s.update(cases=1, pairs=n*n, leaves=counts[2]["windows"], span_records=sum(spans.values()),
             box_sets=len(boxes), line_optima=line is not None, ball_optima=spatial,
             loads=sum(c["pop"] for c in counts),
             heap_visits=sum(c["push"] + c["pop"] + c["peek"] for c in counts),
             tied_pairs=n*n - len(set(exact.values())))
    s["max_multiplicity"] = max(s["max_multiplicity"], maximum)
    return tuple(saved), counts, F(side, d)


def labelled(points, start, rng=None):
    rows = [(start + 7*i, point) for i, point in enumerate(points)]
    if rng is not None:
        rng.shuffle(rows)
    return dict(rows)


def controls(stats):
    rng = Random(63)
    # q.x=4 joins the group at 3 and q.x=7 joins the group at 6.
    # In the 0-start window the 3/6 keys must co-occur: the corresponding
    # original votes (4,0,0) and (6,0,0) meet exactly at (5,0,0).
    for axis in range(3):
        def rotate(v):
            return tuple(v[(k - axis) % 3] for k in range(3))

        p = labelled((rotate((0, 20*i, 0)) for i in range(5)), 10)
        q = labelled(map(rotate, ((0, 0, 0), (3, 100, 0), (4, 20, 0),
                                  (6, 40, 0), (7, 60, 0))), -40)
        p2, q2 = list(p.items()), list(q.items())
        rng.shuffle(p2)
        rng.shuffle(q2)
        require(list(p) != [i for i, _ in p2] and list(q) != [j for j, _ in q2],
                "permutation control", axis)
        good, _, width = audit(p, q, "controls", stats, spatial=True, trace=True)
        reordered, _, _ = audit(dict(p2), dict(q2), "controls", stats, trace=True)
        require(reordered == good, "independent permutations", axis)
        require(width == 7, "side bound attained", axis, width)
        tangent = {(17, -26), (24, -19)}
        centre = rotate((5, 0, 0))
        require(all(norm2(centre, tuple(x - y for x, y in zip(q[j], p[i]))) == 1
                    for i, j in tangent), "exact unit tangency", axis)
        require(any(tangent <= set(leaf) for _, leaf in good), "tangency lost", axis)
        bad = tuple(stream_windows(p, snapped_trie(q, 1), 1, [Counter() for _ in range(3)],
                                   mutation="strict-load"))
        require(not any(tangent <= set(leaf) for _, leaf in bad), "strict-load control", axis)

    p = labelled(((0, 0, 0), (30, 0, 0)), 10)
    q = labelled(((0, 0, 0), (4, 0, 0)), -40)
    good, _, _ = audit(p, q, "controls", stats, line=0, trace=True)
    bad = tuple(stream_windows(p, snapped_trie(q, 1), 1, [Counter() for _ in range(3)],
                               mutation="drop-overlap"))
    require(good[-2:] == (((0, 0, 0), ((10, -40), (10, -33))),
                          ((4, 0, 0), ((10, -33),))) and good[:-1] == bad,
            "exhausted heap still has final overlap", good, bad)

    p = labelled(((0, 0, 0), (30, 0, 0), (60, 0, 0)), 10)
    q = labelled(((0, 0, 0), (3, 0, 0), (6, 0, 0)), -40)
    good, _, _ = audit(p, q, "controls", stats, line=0, trace=True)
    bad = tuple(stream_windows(p, snapped_trie(q, 1), 1, [Counter() for _ in range(3)],
                               mutation="strict-remove"))
    require([a[0] for a, _ in good][-2:] == [0, 6] and
            [a[0] for a, _ in bad][-3:] == [0, 3, 6],
            "remove equality rather than re-anchor there", good, bad)

    grid = tuple(product((0, 4), repeat=3))
    p, q = labelled(grid, 10), labelled(grid, -40, rng)
    good, _, _ = audit(p, q, "controls", stats, trace=True)
    require(sum((10, -40) in leaf for _, leaf in good) == 8,
            "multiplicity bound attained")

    p = labelled(((0, 10*i, 0) for i in range(6)), 10)
    q = labelled(((F(11*i, 10), 10*i, 0) for i in range(6)), -40, rng)
    _, counts, _ = audit(p, q, "controls", stats)
    require(counts[0]["peak_deque"] == 36, "six records per stream", counts)

    # A genuinely 3D, four-support closed optimum at the origin.
    votes = tuple(tuple(a*b for a, b in zip(signs, (F(1, 3), F(2, 3), F(2, 3))))
                  for signs in product((-1, 1), repeat=3) if signs[0]*signs[1]*signs[2] == 1)
    sites = tuple((20*i, -20*i, 20*i) for i in range(4))
    p = labelled(sites, 10, rng)
    q = labelled((tuple(x + y for x, y in zip(v, s)) for v, s in zip(votes, sites)), -40, rng)
    good, _, _ = audit(p, q, "controls", stats, spatial=True, trace=True)
    tangent = {(10 + 7*i, -40 + 7*i) for i in range(4)}
    require(any(tangent <= set(leaf) for _, leaf in good), "tetrahedral contacts lost")
    P, Q, d = integer_units(p, q)
    original, _ = expanded_menu(P, Q, d)
    require(all(norm2(original[label], (0, 0, 0)) == d*d for label in tangent) and
            ball_depth(list(original.values()), d) == 4, "tetrahedral closed optimum")


def line_cases(stats):
    sites = (-6, -4, -3, F(-3, 2), 0, F(1, 2), 2, 3, 6)
    for n in range(4):
        clouds = [t for t in combinations(sites, n)
                  if all(b - a > 2 for a, b in zip(t, t[1:]))]
        for axis in range(3):
            for a, b in product(clouds, repeat=2):
                p = labelled((tuple(x if k == axis else -2 for k in range(3))
                              for x in a), 10)
                q = labelled((tuple(x if k == axis else 3 for k in range(3))
                              for x in reversed(b)), -40)
                audit(p, q, "exhaustive lines", stats, line=axis)


def random_cases(stats):
    def spaced(n, rng):
        points = []
        while len(points) < n:
            v = tuple(F(rng.randrange(-40, 41), rng.choice((2, 3, 5))) for _ in range(3))
            if all(norm2(v, u) > 4 for u in points):
                points.append(v)
        return points

    for seed in SEEDS:
        rng = Random(seed)
        for trial in range(72):
            n = trial % 6 if trial < 48 else rng.randrange(6, 24)
            p, q = spaced(n, rng), spaced(n, rng)
            audit(labelled(p, 10, rng), labelled(q, -40, rng), "random 3D", stats,
                  spatial=n <= 4)


def growing_cases(stats):
    eps = F(1, 10**80 + 7)
    for n in SIZES:
        rng = Random(20261222 + n)
        grid = tuple(tuple(4*((i // b) % 6) - 10 for b in (1, 6, 36)) for i in range(n))
        stacks = tuple((F(i % 5, 5), F(i % 7, 7), -4*i) for i in range(n))
        lines = tuple((-3*i, 0, 0) for i in range(n))
        for p, q, line in (
            (grid, grid, None),
            (stacks, tuple((x - eps, y + eps, z + i % 3) for i, (x, y, z) in
                           enumerate(stacks)), None),
            (lines, tuple((x - eps, y, z) for x, y, z in lines), 0),
        ):
            audit(labelled(p, 10, rng), labelled(q, -40, rng), "growing", stats, line=line)


def main():
    stats = {family: Counter() for family in ("controls", "exhaustive lines", "random 3D", "growing")}
    controls(stats)
    line_cases(stats)
    random_cases(stats)
    growing_cases(stats)
    for family, result in stats.items():
        print(f"{family}: " + " ".join(f"{key}={value}" for key, value in result.items()))
    print("anti-controls: strict load loses tangent pair on all axes; strict remove "
          "adds a window; stopping at heap exhaustion loses a window")
    print("finite exact geometric controls only; no machine-model timing claim")


if __name__ == "__main__":
    main()
