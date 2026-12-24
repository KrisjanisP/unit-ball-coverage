#!/usr/bin/env python3
"""Exact finite refuter for the translated, unpaired vote-cloud construction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, lcm
from random import Random


ZERO = (0, 0, 0)
AXIS = (1, 0, 0)
OBLIQUE = (F(2, 3), F(-2, 3), F(1, 3))
EPS = F(1, 10**80 + 7)
HUGE = (10**180 + 37, -10**181 - 89, F(10**172, 2**257 + 93))
SEEDS = (0, 1729, 20261222)
KEYS = (
    "runs", "reordered_differently", "internal_pairs", "exposure_comparisons",
    "displacement_pairs", "off_guard_pairs", "off_guard_at_distance_2",
    "diagonal_at_distance_2", "exact_optima", "full_centres", "unit_contacts",
)


def norm2(a, b):
    x, y, z = (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    return x * x + y * y + z * z


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def times(s, a):
    return tuple(s * x for x in a)


def build(votes, start=0, weaker_L=None, quadratic=True):
    """Return original-label dictionaries in the common integer unit 1/D."""
    votes = tuple(tuple(map(F, v)) for v in votes)
    n = len(votes)
    M = 1 + max((abs(x) for v in votes for x in v), default=0)
    L = F(256 * M * (n + 1)**6 if weaker_L is None else weaker_L)
    D = lcm(L.denominator, *(x.denominator for v in votes for x in v))

    def clear(x):
        return x.numerator * (D // x.denominator)

    a = clear(L)
    V = tuple(tuple(clear(x) for x in v) for v in votes)
    P = {i: (a * i, a * i * i if quadratic else 0, a * i**3)
         for i in range(start, start + n)}
    Q = {i: plus(P[i], vi) for i, vi in zip(P, V)}
    return D, V, P, Q


def ordered(cloud, order):
    return tuple((i, cloud[i]) for i in order)


def shuffled_orders(cloud, rng):
    a, b = list(cloud), list(cloud)
    rng.shuffle(a)
    rng.shuffle(b)
    return tuple(a), tuple(b)


def geometric_checks(P, Q, D):
    bad = []
    for k, cloud in enumerate((P, Q)):
        for i, j in combinations(cloud, 2):
            ds = norm2(cloud[i], cloud[j])
            if ds <= 4 * D * D:
                bad.append(("not internally separated", k, i, j, F(ds, D * D)))
        for i, (x, y, _) in cloud.items():
            u = 2 * i * x - y
            for j, (xx, yy, _) in cloud.items():
                if i != j and u <= 2 * i * xx - yy:
                    bad.append(("not strictly exposed", k, i, j))
    return bad


def displacement_menu(P, Q):
    return tuple(((i, j), (b[0] - a[0], b[1] - a[1], b[2] - a[2]))
                 for i, a in P for j, b in Q)


def proximity(points, D, offdiag=None):
    """Every unordered centre pair is checked, with exact <=2 adjacency."""
    graph = [0] * len(points)
    bad, ties, guard_ties = None, 0, 0
    hh = 4 * D * D
    bits = tuple(1 << i for i in range(len(points)))
    for i, (x, y, z) in enumerate(points):
        neighbors = 0
        for j in range(i):
            a, b, c = points[j]
            dx, dy, dz = x - a, y - b, z - c
            ds = dx * dx + dy * dy + dz * dz
            if ds <= hh:
                neighbors |= bits[j]
                graph[j] |= bits[i]
                ties += (ds == hh)
                if offdiag is not None and (offdiag[i] or offdiag[j]):
                    guard_ties += (ds == hh)
                    if bad is None:
                        bad = (j, i, F(ds, D * D))
        graph[i] |= neighbors
    return graph, bad, ties, guard_ties


def determinant(a):
    k = len(a)
    if k == 1:
        return a[0][0]
    if k == 2:
        (u, v), (w, x) = a
        return u*x - v*w
    (u, v, w), (x, y, z), (h, i, j) = a
    return u*(y*j - z*i) - v*(x*j - z*h) + w*(x*i - y*h)


def canonical(p, d):
    g = gcd(d, *p)
    return (tuple(x // g for x in p), d // g)


def support_ball(points):
    """Centre of the support's own MEB when affinely independent and active."""
    p = points[0]
    k = len(points) - 1
    if not k:
        return p, 1
    u = [tuple(q[t] - p[t] for t in range(3)) for q in points[1:]]
    A = [[2 * sum(a*b for a, b in zip(x, y)) for y in u] for x in u]
    rhs = [A[i][i] // 2 for i in range(k)]
    d = determinant(A)
    if not d:
        return None
    assert d > 0
    w = [determinant([row[:j] + [rhs[i]] + row[j+1:]
                      for i, row in enumerate(A)]) for j in range(k)]
    if min(w) < 0 or sum(w) > d:
        return None
    return canonical(tuple(d*p[t] + sum(wi*ui[t] for wi, ui in zip(w, u))
                           for t in range(3)), d)


def centre_dist2(c, p):
    (x, y, z), d = c
    a, b, cc = p
    u, v, w = x - d*a, y - d*b, z - d*cc
    return u*u + v*v + w*w


def candidates(points, D, graph):
    """Enumerate all radius<=1 MEB centres via their 1-to-4 active supports.

    An obtuse or degenerate subset's MEB is handled by its smaller active
    support. Thus this also covers repeated sites without deleting labels.
    """
    ans = {(ZERO, 1)}

    def rec(support, mask):
        while mask:
            bit = mask & -mask
            mask ^= bit
            i = bit.bit_length() - 1
            s = support + (points[i],)
            c = support_ball(s)
            if c is not None and centre_dist2(c, s[0]) <= (c[1] * D)**2:
                ans.add(c)
            # An inactive/dependent intermediate support does not prune.
            if len(s) < 4 and mask & graph[i]:
                rec(s, mask & graph[i])

    rec((), (1 << len(points)) - 1)
    return sorted(ans)


def maximum_clique(graph):
    best = 0

    def visit(mask, k):
        nonlocal best
        best = max(best, k)
        while mask and k + mask.bit_count() > best:
            bit = mask & -mask
            mask ^= bit
            visit(mask & graph[bit.bit_length() - 1], k+1)

    visit((1 << len(graph)) - 1, 0)
    return best


def covered(t, points, D):
    r2 = (D * t[1])**2
    return sum(centre_dist2(t, p) <= r2 for p in points)


def relation(t, P, Q, D):
    """Scan original ordered clouds, not the displacement array or vote menu."""
    (x, y, z), d = t
    r2 = (D * d)**2
    hits, contacts = [], 0
    B = tuple((j, d*a, d*b, d*c) for j, (a, b, c) in Q)
    for i, (a, b, c) in P:
        ax, ay, az = d*a + x, d*b + y, d*c + z
        for j, bx, by, bz in B:
            u, v, w = ax - bx, ay - by, az - bz
            d2 = u*u + v*v + w*w
            if d2 <= r2:
                hits.append((i, j))
                contacts += (d2 == r2)
    return hits, contacts


def matching(edges):
    by_left, mates = {}, {}
    for i, j in edges:
        by_left.setdefault(i, []).append(j)

    def augment(i, seen):
        for j in by_left[i]:
            if j not in seen:
                seen.add(j)
                if j not in mates or augment(mates[j], seen):
                    mates[j] = i
                    return True
        return False

    for i in by_left:
        augment(i, set())
    return len(mates)


def audit(data, orders, count, claim=True, sep_only=False, extra=()):
    D, V, P, Q = data
    n = len(P)
    if claim:
        assert not (bad := geometric_checks(P, Q, D)), bad[:3]
    P1, Q1 = ordered(P, orders[0]), ordered(Q, orders[1])
    all_pairs = displacement_menu(P1, Q1)
    A = tuple(p for _, p in all_pairs)
    graph, bad, ties, guard_ties = proximity(A, D, [i != j for (i, j), _ in all_pairs])
    if claim and bad is not None:
        a, b, d2 = bad
        t = canonical(plus(A[a], A[b]), 2)
        raise AssertionError(("forbidden pair", all_pairs[a][0], all_pairs[b][0],
                              d2, tuple(F(x, t[1] * D) for x in t[0]),
                              relation(t, P1, Q1, D)[0]))
    count.update(runs=1, reordered_differently=(orders[0] != orders[1]),
                 internal_pairs=2*comb(n, 2) if claim else 0,
                 exposure_comparisons=2*n*(n-1) if claim else 0,
                 displacement_pairs=comb(n*n, 2),
                 off_guard_pairs=comb(n*n, 2)-comb(n, 2),
                 off_guard_at_distance_2=guard_ties, diagonal_at_distance_2=ties-guard_ties)
    if sep_only:
        return

    # Three separately generated menus; full/matching scored from actual cloud edges.
    by_p = dict(P1)
    diag = tuple(tuple(b[k] - by_p[j][k] for k in range(3)) for j, b in Q1)
    vg = proximity(V, D)[0]
    vote_opt = max(covered(t, V, D) for t in candidates(V, D, vg))
    diag_opt = 0
    for t in candidates(diag, D, proximity(diag, D)[0]):
        edges, _ = relation(t, P1, Q1, D)
        diag_opt = max(diag_opt, sum(i == j for i, j in edges))

    full_opt, match_opt, contacts = 0, 0, 0
    ctrs = set(candidates(A, D, graph))
    ctrs.update(extra)
    by_label = tuple(zip(P, V))
    for t in sorted(ctrs):
        edges, on = relation(t, P1, Q1, D)
        m = matching(edges)
        if claim:
            diag_labels = {i for i, j in edges if i == j}
            assert (len(diag_labels) == len(edges) or len(edges) == 1), (t, edges)
            r2 = (D * t[1])**2
            assert m == len(edges) and diag_labels == {
                i for i, v in by_label if centre_dist2(t, v) <= r2
            }, (t, edges)
            if n <= 4:
                assert set(edges) == {
                    pair for pair, p in all_pairs if centre_dist2(t, p) <= r2
                }, (t, edges)
        full_opt, match_opt = max(full_opt, len(edges)), max(match_opt, m)
        contacts += on
    clique = maximum_clique(vg)
    assert vote_opt <= clique and full_opt <= maximum_clique(graph)
    result = (vote_opt, diag_opt, full_opt, match_opt)
    if claim:
        assert result == (vote_opt,) * 4, result
    count.update(exact_optima=1, full_centres=len(ctrs), unit_contacts=contacts)
    return result, clique


def run_case(votes, rng, count, start=0, expected=None, all_orders=False,
             sep_only=False, probe=False):
    data = build(votes, start=start)
    D, V, P, _ = data
    if all_orders:
        orders = product(permutations(P), repeat=2)
    else:
        orders = (shuffled_orders(P, rng),)
    extra = []
    if probe:
        for v in V:
            for s in (1-EPS, F(1), 1+EPS):
                a = times(s, OBLIQUE)
                h = lcm(*(x.denominator for x in a))
                t = canonical(tuple(h*x + d.numerator*(h//d.denominator)*D
                                    for x, d in zip(v, a)), h)
                r2 = (D*t[1])**2
                d2 = centre_dist2(t, v)
                assert (d2 <= r2) == (s <= 1) and (d2 == r2) == (s == 1)
                extra.append(t)
    for a, b in orders:
        try:
            outcome = audit(data, (a, b), count, sep_only=sep_only, extra=extra)
            if expected is not None:
                assert outcome == expected, (outcome, expected)
        except AssertionError as e:
            raise AssertionError(("case", start, votes, a, b, e.args)) from e


TRI = ((1, 0, 0), (F(-3, 5), F(4, 5), 0), (F(-3, 5), F(-4, 5), 0))
TET = ((0, 0, 1), (F(4, 5), 0, F(-3, 5)),
       (F(-12, 25), F(16, 25), F(-3, 5)), (F(-12, 25), F(-16, 25), F(-3, 5)))


def fixtures():
    yield "empty", (), 0, 0
    yield "single", (ZERO,), 1, 1
    yield "repeated zero", (ZERO,) * 10, 10, 10
    yield "repeated huge", (HUGE,) * 6, 6, 6
    yield "distinct tied winning centres", ((-9, 0, 0),)*2 + ((9, 0, 0),)*2, 2, 2
    yield "collinear tangent chain", ((0, 0, 0), (2, 0, 0), (4, 0, 0)), 2, 2
    yield "coplanar rank deficient", ((1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)), 4, 4
    for k, base in ((2, (OBLIQUE, times(-1, OBLIQUE))), (3, TRI), (4, TET)):
        for s, tag in ((1-EPS, "inside"), (F(1), "boundary"), (1+EPS, "outside")):
            v = tuple(times(s, v) for v in base)
            expected = k - (s > 1)
            clique = k - (s > 1 and k == 2)
            yield f"{tag} support-{k}", v, expected, clique
            yield f"huge-shifted {tag} support-{k}", tuple(plus(p, HUGE) for p in v), expected, clique


def random_votes(rng, n, k):
    if k == 0:
        return tuple(tuple(F(rng.randrange(-8, 9), rng.randrange(1, 9)) for _ in range(3))
                     for _ in range(n))
    if k == 1:
        return tuple(tuple(rng.randrange(-9, 10) for _ in range(3)) for _ in range(n))
    if k == 2:
        pool = tuple(tuple(rng.randrange(-2, 3) for _ in range(3)) for _ in range(3))
        return tuple(rng.choice(pool) for _ in range(n))
    if k == 3:
        return tuple(plus(HUGE, times(1 + rng.choice((-EPS, 0, EPS)), rng.choice(TET)))
                     for _ in range(n))
    if k == 4:
        ds = (97, 3**101, 2**257 + 93, 10**93 + 13)
        return tuple(tuple(F((10**150 + rng.randrange(100)) * rng.choice((-1, 1)),
                             rng.choice(ds)) for _ in range(3)) for _ in range(n))
    if k == 5:
        return tuple((F(rng.randrange(-50, 51), 37) + 10*rng.randrange(3),
                      F(rng.randrange(-50, 51), 37), 0) for _ in range(n))
    return tuple(times(F(rng.randrange(-4, 5), rng.randrange(1, 5)), OBLIQUE)
                 for _ in range(n))


def controls():
    def outcome(data):
        ids = tuple(data[2])
        return audit(data, (ids, ids), Counter(), claim=False)[0]

    weak = build((ZERO, ZERO), weaker_L=1)
    assert outcome(weak) == (2, 2, 3, 2)
    assert geometric_checks(weak[2], weak[3], weak[0])
    assert relation(((1, 1, 1), 2), tuple(weak[2].items()), tuple(weak[3].items()), 1)[0] == [
        (0, 0), (0, 1), (1, 1)
    ]

    swapped = build(((2, 2, 2), (-2, -2, -2)), weaker_L=2)
    assert outcome(swapped) == (1, 1, 2, 2)
    failures = geometric_checks(swapped[2], swapped[3], swapped[0])
    assert failures and all(b[0] == "not strictly exposed" for b in failures)

    fixed_L = 256 * 3**6
    swap_votes = ((fixed_L,)*3, (-fixed_L,)*3)
    assert outcome(build(swap_votes)) == (1, 1, 1, 1)
    assert outcome(build(swap_votes, weaker_L=fixed_L)) == (1, 1, 2, 2)
    assert outcome(build((ZERO, ZERO), weaker_L=0)) == (2, 2, 4, 2)

    D, V, P, Q = build((ZERO, (1, -1, -1)), weaker_L=1)
    slots, _ = relation(((1, 0, 0), 1), tuple(P.items()), tuple(Q.items()), D)
    assert (0, 0) in slots and (0, 1) in slots
    assert norm2(Q[0], Q[1]) == 4
    guarded = displacement_menu(tuple(P.items()), tuple(Q.items()))
    assert proximity(tuple(a for _, a in guarded), D,
                     [i != j for (i, j), _ in guarded])[-1] > 0

    valid = build((ZERO, ZERO))
    D, _, P, Q = valid
    wrong_Q = dict(enumerate((Q[1], Q[0])))
    actual = audit(valid, ((0, 1), (1, 0)), Counter())[0]
    assert actual == (2, 2, 2, 2)
    assert outcome((D, valid[1], P, wrong_Q)) == (2, 1, 2, 2)

    D, _, P, Q = build((ZERO,) * 3, quadratic=False)
    assert ("not strictly exposed", 0, 1, 2) in geometric_checks(P, Q, D)
    for start in (0, 1):
        for n in range(17):
            D, _, P, Q = build((ZERO,) * n, start=start, quadratic=False)
            all_pairs = displacement_menu(tuple(P.items()), tuple(Q.items()))
            assert proximity(tuple(a for _, a in all_pairs), D,
                             [i != j for (i, j), _ in all_pairs])[1] is None

    D, _, P, Q = build((ZERO,) * 3, start=-1, quadratic=False)
    t = (P[1], 1)
    assert relation(t, tuple(P.items()), tuple(Q.items()), D)[0] == [(-1, 0), (0, 1)]
    correct = build((ZERO,)*3, start=-1)
    assert audit(correct, ((-1, 0, 1), (-1, 0, 1)), Counter())[0] == (3, 3, 3, 3)

    preprojection = ((0, -2, 0), (0, 2, 0))
    original = build(preprojection)
    assert outcome(original) == (1, 1, 1, 1)
    D, V, P, Q = original
    def project(p):
        return (p[0], 0, p[2])

    projected = (D, V, {i: project(p) for i, p in P.items()},
                 {i: project(q) for i, q in Q.items()})
    assert outcome(projected) == (1, 2, 2, 2)

    print("controls (V/prescribed/full/matching): weak L=1 gives 2/2/3/2;"
          " weak L=2 with swapped clouds gives 1/1/2/2; exact distance-2 "
          "diagonal/off-diagonal contact; wrong slot labels give 2/1/2/2")
    print("scale controls: M forced to 1 gives 1/1/2/2; omitting +1 for zero votes gives 2/2/4/2")
    print("omit i^2: exposure fails; no guarded collision for zero votes with "
          "n<=16 at starts 0,1; signed labels -1,0,1 give two off-diagonals;"
          " projecting away vote y as well changes the score")


def main():
    if not __debug__:
        raise SystemExit("Run without -O: assertions are part of the audit.")
    counts = {}
    rng = Random(4891)
    controls()
    axes = (ZERO,) + tuple(tuple(s if i == j else 0 for j in range(3))
                           for i, s in product(range(3), (-1, 1)))
    line = tuple((x, 0, 0) for x in range(-2, 3))
    rational = (ZERO, OBLIQUE, times(-1-EPS, OBLIQUE), TRI[1], TRI[2])
    for name, alphabet, cutoff in (("axes7", axes, 4), ("line5", line, 4),
                                   ("rational5", rational, 5)):
        counts[name] = Counter()
        for n in range(cutoff+1):
            for votes in product(alphabet, repeat=n):
                run_case(votes, rng, counts[name])

    counts["boundary"] = Counter()
    cases = list(fixtures())
    for name, votes, k, c in cases:
        for start in (0, 1):
            run_case(votes, rng, counts["boundary"], start=start, expected=((k,)*4, c),
                     probe=True)
        if "outside" in name:
            print(f"{name}: optimum={k}, pair-distance clique={c}")

    counts["all_orders"] = Counter()
    shift = (F(17, 11), F(-13, 19), F(41, 7))
    for votes, k, c in (((), 0, 0), ((ZERO,), 1, 1), ((AXIS, times(-1, AXIS)), 2, 2),
                        (tuple(plus(v, shift) for v in TRI), 3, 3),
                        (tuple(plus(v, shift) for v in TET), 4, 4)):
        run_case(votes, rng, counts["all_orders"], expected=((k,)*4, c), all_orders=True)
    D, _, P, Q = build(((-9, 0, 0),)*2 + ((9, 0, 0),)*2)
    for t in ((-9*D, 0, 0), (9*D, 0, 0)):
        assert len(relation((t, 1), tuple(P.items()), tuple(Q.items()), D)[0]) == 2

    for seed in SEEDS:
        name = f"random_{seed}"
        counts[name] = Counter()
        r = Random(seed)
        for k in range(77):
            n = r.randrange(10) if k < 73 else (10, 12, 16, 20)[k-73]
            run_case(random_votes(r, n, k % 7), rng, counts[name])

    counts["separation_only"] = Counter()
    for n, k in ((24, 3), (32, 4), (48, 1)):
        run_case(random_votes(rng, n, k), rng, counts["separation_only"], sep_only=True)

    print("exhaustive axes7/line5 lengths 0..4, rational5 lengths 0..5;"
          " boundary fixtures at starts 0 and 1;"
          " all independent order pairs for one fixture per n=0..4; reorder seed=4891")
    print("random seeds 0, 1729, 20261222: 73 n=0..9 and n=10,12,16,20 each;"
          " separation-only n=24,32,48")
    print("family," + ",".join(KEYS))
    for k, c in (*counts.items(), ("TOTAL", sum(counts.values(), Counter()))):
        print(k + "," + ",".join(str(c[key]) for key in KEYS))
    print("Verdict: no counterexample found to the stated family in these finite tests.")


if __name__ == "__main__":
    main()
