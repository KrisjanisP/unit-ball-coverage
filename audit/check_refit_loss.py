#!/usr/bin/env python3
"""Exact regression for the refit-loss proposition in paper/rebuild/examples.tex.

The family sweep includes abstract feasible families, not just ones realizable
by balls. At size n it uses labels 0 through n-1 (n = 0, ..., 5).
"""
from fractions import Fraction as F
from itertools import combinations


VOTES = ((1, 1, 1), (2, 2, 2), (F(5, 2),) * 3,
         (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
RADIUS = F(3, 2)
TETRA = frozenset((0, 3, 4, 5))
AXIAL = frozenset((0, 1, 2))


def expect(label, actual, expected):
    if actual != expected:
        raise SystemExit(f"{label}: expected {expected!r}, got {actual!r}")


def dist2(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve(rows):
    """Gauss-Jordan on a Fraction augmented matrix; None denotes singular."""
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return tuple(row[-1] for row in rows)


def least_ball(points):
    """Return (centre, squared radius) for a finite set in three dimensions."""
    if not points:
        return (F(0),) * 3, F(0)
    best = None
    # The least ball's centre is in the convex hull of its boundary points.
    # Caratheodory gives an affinely independent support of at most four.
    for k in range(1, min(4, len(points)) + 1):
        for a, *rest in combinations(points, k):
            ds = [tuple(F(x) - y for x, y in zip(p, a)) for p in rest]
            # In aff(support), c = a + sum_j alpha_j d_j. Equating squared
            # distances to a and a + d_i gives G alpha = (|d_i|^2 / 2)_i.
            alpha = solve([[dot(d, e) for e in ds] + [dot(d, d) / 2]
                           for d in ds])
            if alpha is None:
                continue
            c = tuple(F(x) + sum(t * d[i] for t, d in zip(alpha, ds))
                      for i, x in enumerate(a))
            r2 = dist2(c, a)
            if (best is None or r2 < best[1]) and all(
                dist2(c, p) <= r2 for p in points
            ):
                best = c, r2
    if best is None:
        raise SystemExit(f"no enclosing support for {points!r}")
    return best


def faces(labels, k):
    return tuple(map(frozenset, combinations(labels, k)))


def levels(n):
    return tuple(faces(range(n), k) for k in range(n + 1))


def balls(votes, layers):
    return {s: least_ball(tuple(votes[i] for i in sorted(s)))
            for layer in layers for s in layer}


def feasible(enclosing, radius):
    return {s for s, (_, r2) in enclosing.items() if r2 <= radius ** 2}


def hits(votes, centre, radius):
    return frozenset(i for i, p in enumerate(votes) if dist2(centre, p) <= radius ** 2)


def maximum_cliques(layers, family):
    for layer in reversed(layers):
        cliques = {s for s in layer if all(e in family for e in faces(s, 2))}
        if cliques:
            return cliques
    raise SystemExit("even the empty clique is missing")


def refit(n, clique, family):
    """Return (weighted score, overlap with clique, total inliers).

    Every feasible subset extends to an actual hit set. The positive weights
    mean the maximum over feasible subsets equals the maximum over hit sets.
    """
    counts = ((len(s & clique), len(s)) for s in family)
    return max(((n + 1) * inside + total, inside, total) for inside, total in counts)


def check_geometry():
    layers = levels(len(VOTES))
    enclosing = balls(VOTES, layers)
    family = feasible(enclosing, RADIUS)
    expect("six labelled subsets tested", len(enclosing), 64)
    histogram = tuple(sum(s in family for s in layer) for layer in layers)
    expect("six feasible counts by size", histogram, (1, 6, 9, 1, 0, 0, 0))
    expect("six feasible triples", family.intersection(layers[3]), {AXIAL})
    expect("axial triple ball", enclosing[AXIAL], ((F(7, 4),) * 3, F(27, 16)))
    edges = set(faces(TETRA, 2) + faces(AXIAL, 2))
    expect("pair graph from vote distances",
           {s for s in layers[2] if dist2(*(VOTES[i] for i in s)) <= (2 * RADIUS) ** 2},
           edges)
    expect("pair graph from enclosing balls", family.intersection(layers[2]), edges)
    expect("six maximum cliques", maximum_cliques(layers, family), {TETRA})
    expect("six refit (score, overlap, total)", refit(6, TETRA, family), (16, 2, 2))
    expect("six joint without clique priority", max(map(len, family)), 3)

    # In particular, deleting label 5 gives the first-five instance.
    five_layers = levels(5)
    for removed in (5, 4, 3):
        remaining = tuple(i for i in range(6) if i != removed)
        restricted = {frozenset(j for j, i in enumerate(remaining) if i in s)
                      for s in family if removed not in s}
        cliques = maximum_cliques(five_layers, restricted)
        other = frozenset((0, 3, 4))
        expect(f"maximum cliques after deleting {removed}", cliques, {other, AXIAL})
        expect(f"refits after deleting {removed}",
               {c: refit(5, c, restricted) for c in cliques},
               {other: (14, 2, 2), AXIAL: (21, 3, 3)})
        expect(f"joint after deleting {removed}", max(map(len, restricted)), 3)
    print(f"geometry: 64 subsets, feasible by size={histogram}; "
          "six refit=16 (total 2), joint=3; five refit totals 2 and 3")

    # Raising the tolerance restores all four tetrahedral faces but not
    # the tetrahedron. The same maximum clique now refits without loss.
    wider = feasible(enclosing, F(5, 3))
    expect("wider feasible family", wider, family.union(faces(TETRA, 3)))
    expect("wider maximum cliques", maximum_cliques(layers, wider), {TETRA})
    expect("wider refit", refit(6, TETRA, wider), (24, 3, 3))
    expect("wider joint", max(map(len, wider)), 3)

    # A primary-only tie rule can return a loss even at n=4. Use actual hit
    # sets to ensure the shorter tie is not just a subset of a longer hit set.
    votes = (VOTES[0], VOTES[3], VOTES[4], (0, 0, -2))
    four_layers = levels(4)
    four = feasible(balls(votes, four_layers), RADIUS)
    clique = frozenset((0, 1, 2))
    expect("tie control maximum cliques", maximum_cliques(four_layers, four),
           {clique, frozenset((1, 2, 3))})
    expect("tie control refit", refit(4, clique, four), (13, 2, 3))
    expect("tie control short hit set", hits(votes, (1, 0, 0), RADIUS), frozenset((0, 1)))
    expect("tie control long hit set", hits(votes, (0, 0, -1), RADIUS), frozenset((1, 2, 3)))

    tangent = ((0, 0, 0), (3, 0, 0))
    centre, r2 = least_ball(tangent)
    expect("closed-only tangent radius", r2, RADIUS ** 2)
    expect("closed tangent hit set", hits(tangent, centre, RADIUS), frozenset((0, 1)))
    print("controls: radius 5/3 restores all tetrahedral faces; dropping priority "
          "recovers 3 at six; omitting the tie-break can lose at four; closed tangency fits")


def downward_families(layers):
    def extend(k, family):
        if k >= len(layers):
            yield family
            return
        # A k-set is optional exactly when all immediate predecessors are
        # present. Choices within this layer do not depend on one another.
        optional = [s for s in layers[k] if all(s - {i} in family for i in s)]
        for count in range(len(optional) + 1):
            for selection in combinations(optional, count):
                yield from extend(k + 1, family.union(selection))

    yield from extend(2, set().union(*layers[:2]))


def check_families():
    rows = []
    for n in range(6):
        layers = levels(n)
        families = choices = failing_families = failing_choices = all_failing = 0
        for family in downward_families(layers):
            cliques = maximum_cliques(layers, family)
            joint = max(map(len, family))
            losses = sum(refit(n, c, family)[2] < joint for c in cliques)
            families += 1
            choices += len(cliques)
            failing_families += losses > 0
            failing_choices += losses
            all_failing += losses == len(cliques)
        rows.append((families, choices, failing_families, failing_choices, all_failing))
    for label, actual, expected in zip(
        ("families", "maximum-clique choices", "families with a loss",
         "losing choices", "families without a successful alternative"),
        zip(*rows),
        ((1, 1, 2, 9, 114, 6894), (1, 1, 3, 14, 197, 11991),
         (0, 0, 0, 0, 0, 210), (0, 0, 0, 0, 0, 210), (0, 0, 0, 0, 0, 0)),
    ):
        expect(label, actual, expected)
        print(f"n=0..5 {label}: {actual}")


if __name__ == "__main__":
    check_geometry()
    check_families()
