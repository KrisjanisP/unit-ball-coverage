#!/usr/bin/env python3
"""Finite exact checks of the separated-grid joint-budget lower bound.

For integer d >= 2, 1 <= K <= N and 0 <= b <= binom(N,d), the construction
uses the largest m >= 1 with s = 2*d*m <= K and N*s**(d-1) <= b. It packs
floor(N/s) separated s-site grids and pads with isolated sites; if there is
no eligible m, all N sites are isolated. In the closed unit-ball model,
the depth is the maximum number of sites covered, and the joint count
counts distinct labelled d-subsets covered by at least one ball. The
construction aims for depth <= K, joint count <= b, and at least
(N + min(b, N*K**(d-1))) / (2*(4*d)**d) distinct maximum hit sets.

Run from the project root (Python 3.10+, standard library only):
    python3 -B -u audit/check_joint_budget.py arithmetic
    python3 -B -u audit/check_joint_budget.py geometry

Arithmetic exhausts d=2..8 and N=1..18, probes integer thresholds up to
d=16 and N=96, and adds structured large-integer and seeded random cases.
Geometry tests small rational grids in d=2..7, including legal budgets
near grid transitions, padding and isolation. Point coordinates are
integer numerators over r; a radius-r ball on these numerators is a unit
ball in the original coordinates. Both suites include negative controls.
These are finite regressions, not a proof of the bound or of an algorithmic
lower bound in any model.
"""

import argparse
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product
from math import comb
from random import Random
from time import monotonic


SEED = 260122


def require(condition, label, *details):
    if not condition:
        # A failed large-integer case may exceed Python's decimal digit limit.
        summary = tuple(
            f"<integer, {x.bit_length()} bits>" if isinstance(x, int) and x.bit_length() > 2000
            else x for x in details
        )
        raise SystemExit(f"{label}: {summary!r}")


def largest(d, n, k, b):
    """Largest eligible m, with zero used as the all-isolated sentinel."""
    lo, hi = 0, k // (2 * d) + 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        if n * (2 * d * m) ** (d - 1) <= b:
            lo = m
        else:
            hi = m
    return lo


def case(d, n, k, b, m=None):
    """Grid choice, grid size, block count, padding, and the scaled bound."""
    m = largest(d, n, k, b) if m is None else m
    s = 2 * d * m
    q, r = divmod(n, s) if m else (0, n)
    lb = q * m**d if m else n
    lhs = n + min(b, n * k ** (d - 1))
    rhs = 2 * (4 * d)**d * lb
    return m, s, q, r, lhs, rhs


def arithmetic():
    seen = Counter()
    worst = (0, 1, None)

    def test(family, d, n, k, b, c):
        nonlocal worst
        require(d >= 2 and 1 <= k <= n and 0 <= b <= c,
                "arithmetic input outside hypotheses", family, d, n, k, b, c)
        m, s, q, r, lhs, rhs = case(d, n, k, b)
        require(not m or (s <= k and n * s ** (d - 1) <= b and q >= 1),
                "grid choice is not eligible", d, n, k, b, m)
        ss = s + 2 * d
        require(ss > k or n * ss ** (d - 1) > b,
                "next grid size is eligible", d, n, k, b, m)
        require(not m or (d * (m + 1) <= k and q * comb(s, d) <= b),
                "construction exceeds a budget", d, n, k, b, m)
        require(lhs <= rhs, "scaled count bound fails", d, n, k, b, m, q, r, lhs, rhs)
        seen[family] += 1
        seen["m=0"] += m == 0
        seen["m=1"] += m == 1
        seen["padded grid"] += bool(m and r)
        seen["unpadded grid"] += bool(m and not r)
        if lhs * worst[1] > rhs * worst[0]:
            worst = lhs, rhs, (d, n, k, b, m, q, r)

    def near(*xs):
        return {x + e for x in xs for e in (-1, 0, 1)}

    for d in range(2, 9):
        for n in range(1, 19):
            c = comb(n, d)
            for k in range(1, n + 1):
                for b in range(c + 1):
                    test("exhaustive", d, n, k, b, c)
    print("exhaustive done", seen["exhaustive"], flush=True)

    for d in range(2, 17):
        for n in range(1, 97):
            c = comb(n, d)
            thresholds = [n * s ** (d - 1) for s in range(2 * d, n + 2 * d + 1, 2 * d)]
            for k in range(1, n + 1):
                q = k // (2 * d)
                budgets = near(0, c, n * k ** (d - 1), *thresholds[:q + 1])
                for b in sorted(budgets):
                    if 0 <= b <= c:
                        test("threshold", d, n, k, b, c)
    print("threshold done", seen["threshold"], flush=True)

    for d in (2, 3, 4, 8, 16, 32, 64, 128):
        for m0 in (1, 2, 7, 1000, 10**12, 2**127, 2**511):
            s0 = 2 * d * m0
            for q0 in (1, 2, 3, 2**31):
                for r0 in (0, 1, s0 - 1):
                    n = q0 * s0 + r0
                    c = comb(n, d)
                    for k in sorted({s0 - 1, s0, s0 + 1, s0 + 2 * d - 1, s0 + 2 * d, n}):
                        if not 1 <= k <= n:
                            continue
                        budgets = near(
                            0, c, n * k ** (d - 1), n * s0 ** (d - 1),
                            n * (s0 + 2 * d) ** (d - 1),
                        )
                        for b in sorted(budgets):
                            if 0 <= b <= c:
                                test("extreme", d, n, k, b, c)
    print("extreme done", seen["extreme"], flush=True)

    rng = Random(SEED)
    for i in range(12_000):
        d = rng.randint(2, (12, 64, 8, 32)[i % 4])
        n = (rng.randint(1, 30_000) if i % 4 < 2 else
             1 + rng.getrandbits((127, 256)[i % 2]))
        k = rng.randint(1, n) if i % 7 else rng.choice([1, n])
        c = comb(n, d)
        j = i % 5
        if j == 0:
            b = rng.randint(0, c)
        elif j == 1:
            b = n * (2 * d * rng.randint(1, 1 + k // (2 * d))) ** (d - 1) + rng.randint(-1, 1)
        elif j == 2:
            b = n * k ** (d - 1) + rng.randint(-1, 1)
        else:
            b = rng.choice([0, 1, c - 1, c])
        test("random", d, n, k, max(0, min(c, b)), c)

    print("arithmetic", dict(seen), "seed", SEED, "worst LHS/RHS", worst)
    n = 1024
    rc = case(2, n, n, comb(n, 2), m=1)
    require(rc[-2] > rc[-1], "nonlargest-legal-m control did not break the bound", rc)
    print("nonlargest-legal-m negative control", (2, n, n, comb(n, 2)), rc)


def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def norm2(q):
    return sum(x * x for x in q)


@lru_cache(maxsize=240_000)
def offset(v):
    """Circumcentre offset in the affine span, as numerator and denominator."""
    k = len(v)
    gram = [[sum(a * b for a, b in zip(q, r)) for r in v] for q in v]
    for i, row in enumerate(gram):
        row.append(row[i])
    prev = 1
    for j in range(k):
        diag = gram[j][j]
        if not diag:
            return None
        for i in range(j + 1, k):
            q = gram[i][j]
            for z in range(j + 1, k + 1):
                a, rem = divmod(diag * gram[i][z] - q * gram[j][z], prev)
                require(rem == 0, "nonintegral fraction-free elimination", v, i, j, z)
                gram[i][z] = a
            gram[i][j] = 0
        prev = diag
    # Solve G*z = det(G)*diag(G); then v^T*z / (2*det(G)) is the offset.
    z = [0] * k
    for i in range(k - 1, -1, -1):
        z[i], rem = divmod(
            prev * gram[i][k] - sum(gram[i][j] * z[j] for j in range(i + 1, k)),
            gram[i][i],
        )
        require(rem == 0, "nonintegral back-substitution", v, i)
    return tuple(sum(a * b for a, b in zip(z, vc)) for vc in zip(*v)), 2 * prev


def covered(points, c, r):
    return sum(1 << i for i, q in enumerate(points)
               if norm2(tuple(a - b for a, b in zip(q, c))) <= r * r)


@cache
def scan(d, r, points):
    """Compute depth and joint count exactly without any grid or component IDs.

    Each coverable nonempty set has a minimum enclosing ball supported by
    at most d+1 affinely independent sites, with centre in their affine
    span. Enumerating eligible supports and testing closed balls of radius
    r at their circumcentres therefore finds every inclusion-maximal hit
    set. A joint d-subset need not occur in a *maximum* hit set: count
    d-subsets of all inclusion-maximal hit sets, deduplicating by label.
    """
    n = len(points)
    radius2 = r * r
    diff = [[tuple(b - a for a, b in zip(p, q)) for q in points] for p in points]
    neighbors = [sum(1 << j for j, v in enumerate(row) if norm2(v) <= 4 * radius2)
                 for row in diff]
    allbits = (1 << n) - 1
    hits = set()
    attempted = accepted = 0

    def visit(support, later, compatible):
        nonlocal attempted, accepted
        if support:
            attempted += 1
            a = support[0]
            v = tuple(diff[a][j] for j in support[1:])
            center = offset(v) if v else ((0,) * d, 1)
            if center is not None:
                num, den = center
                bound = den * den * radius2
                if norm2(num) <= bound:
                    accepted += 1
                    h = 0
                    for j in bits(compatible):
                        if sum((den * x - y)**2 for x, y in zip(diff[a][j], num)) <= bound:
                            h |= 1 << j
                    hits.add(h)
            else:
                # This affine dependence persists in all extensions.
                return
        if len(support) < d + 1:
            while later:
                ls = later & -later
                j = ls.bit_length() - 1
                later ^= ls
                visit(support + (j,), later & neighbors[j], compatible & neighbors[j])

    visit((), allbits, allbits)
    maximal = []
    for mask in sorted(hits, key=int.bit_count, reverse=True):
        if not any(mask & h == mask for h in maximal):
            maximal.append(mask)
    require(maximal, "oracle found no hit set", d, r, n)
    depth = maximal[0].bit_count()
    maxima = frozenset(h for h in maximal if h.bit_count() == depth)
    joint = {c for mask in maximal for c in combinations(bits(mask), d)}
    return depth, maxima, len(joint), attempted, accepted, tuple(maximal)


def arrangement(d, m, t, p, grid_step=None):
    r = 32 * d * m * m if m else 1
    local = [tuple((4 * k + sign * (r - 1)) if i == axis else 0 for i in range(d))
             for axis in range(d) for sign in (-1, 1) for k in range(m)]
    step = 10 * r if grid_step is None else grid_step
    points = tuple(tuple(a * step + x for x in q) for a in range(t) for q in local)
    pads = tuple((10 * r * (t + k),) * d for k in range(p))
    return r, points + pads


def expected(d, m, t, p):
    if not m:
        return frozenset(1 << i for i in range(p))
    block = [sum(1 << (j * 2 * m + (m if sign > 0 else 0) + k)
                 for j, b in enumerate(bs) for sign in (-1, 1) for k in range(m)
                 if (k <= b if sign > 0 else k >= b))
             for bs in product(range(m), repeat=d)]
    return frozenset(h << (2 * d * m * a) for a in range(t) for h in block)


def geometry():
    grid_ranges = {2: 6, 3: 4, 4: 3, 5: 2, 6: 1, 7: 1}
    aff_ranges = {2: 5, 3: 3, 4: 2, 5: 1, 6: 1}
    checked = {}
    seen = Counter()

    def check(d, m, t, p):
        key = (d, m, t, p)
        if key in checked:
            return checked[key]
        r, points = arrangement(d, m, t, p)
        require(len(set(points)) == len(points), "coincident sites", key)
        q = scan(d, r, points)
        dep, maxim, joint, attempted, accepted, _ = q
        target = d * (m + 1) if m else 1
        require(dep == target, "unexpected depth", key, dep, target)
        require(maxim == expected(d, m, t, p), "unexpected maximum hit sets", key, q)
        target = t * m**d if m else p
        require(len(maxim) == target, "unexpected maximum hit-set count", key, len(maxim), target)
        if m:
            for a in range(t):
                for bs in product(range(m), repeat=d):
                    h = covered(points, tuple(10 * r * a + 4 * b for b in bs), r)
                    require(h in maxim, "designated centre misses maximum", key, a, bs, h)
            if t > 1:
                target = t * check(d, m, 1, 0)[2]
                require(joint == target, "joint count is not additive", key, joint, target)
        else:
            require(joint == 0, "isolated sites have a coverable d-subset", key, joint)
        seen["oracle supports"] += attempted
        seen["oracle accepted"] += accepted
        seen["max masks"] += len(maxim)
        seen["joint masks"] += joint
        seen["padded configs"] += bool(m and p)
        seen["isolated configs"] += not m
        checked[key] = q
        return q

    for d, top in grid_ranges.items():
        for m in range(1, top + 1):
            check(d, m, 1, 0)
    print("standalone grids done", len(checked), flush=True)

    def legal(d, n, k, b):
        require(d >= 2 and 1 <= k <= n and 0 <= b <= comb(n, d),
                "geometry input outside hypotheses", d, n, k, b)
        m, _, t, p, lhs, rhs = case(d, n, k, b)
        dep, maxim, joint, *_ = check(d, m, t, p)
        require(dep <= k and joint <= b,
                "oracle exceeds a budget", d, n, k, b, m, t, p, dep, joint)
        require(lhs <= 2 * (4 * d)**d * len(maxim),
                "oracle count violates the scaled bound", d, n, k, b, m, t, p, lhs, rhs)
        seen["legal parameter checks"] += 1

    legal(2, 1, 1, 0)
    legal(7, 3, 3, 0)
    for d, top in aff_ranges.items():
        for m0 in range(1, top + 1):
            s0 = 2 * d * m0
            n0 = s0
            while comb(n0, d) < n0 * s0 ** (d - 1):
                n0 += 1
            ns = sorted({n0 - 1, n0, *(n0 + (a - n0) % s0 for a in (0, 1, s0 - 1))})
            for n in ns:
                c = comb(n, d)
                b0 = n * s0 ** (d - 1)
                for k in (s0 - 1, s0):
                    for b in sorted({0, c, *(b0 + e for e in (-1, 0, 1) if 0 <= b0 + e <= c)}):
                        legal(d, n, k, b)
    print("geometry", dict(seen), "unique configs", len(checked),
          "grid ranges", grid_ranges, "joint grid ranges", aff_ranges)

    dep, maxim, joint, *_ = check(2, 1, 2, 1)
    require((dep, len(maxim), joint) == (4, 2, 12),
            "unexpected forced-m geometry", dep, len(maxim), joint)
    require(dep > 3 and joint <= 36, "depth-only control failed", dep, joint)
    require(dep <= 4 and joint > 11, "joint-only control failed", dep, joint)
    print("negative controls, forced m=1 on N=9:",
          "(K,b)=(3,36) depth 4;", "(K,b)=(4,11) joint count 12")
    r, points = arrangement(2, 1, 2, 1, grid_step=1)
    close = scan(2, r, points)
    require((close[0], len(close[1]), close[2]) == (8, 1, 28),
            "short-shift control did not alter geometry", close)
    print("short-shift negative control", close[0], len(close[1]), close[2])
    tri = ((0, 0, 0), (4, 0, 0), (2, 3, 0))
    require(all(norm2(tuple(a - b for a, b in zip(p, q))) <= 16
                for p, q in combinations(tri, 2)),
            "triangle control has an uncovered pair")
    require(scan(3, 2, tri)[:3] == (2, frozenset((3, 5, 6)), 0),
            "pairwise-but-not-joint control failed")
    print("pairwise-but-not-joint negative control: 3 pairs, 0 triples, tangent pair included")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    suites = {"arithmetic": arithmetic, "geometry": geometry}
    parser.add_argument("suite", choices=suites)
    args = parser.parse_args()
    start = monotonic()
    suites[args.suite]()
    print(f"elapsed {monotonic() - start:.3f}s")


if __name__ == "__main__":
    main()
