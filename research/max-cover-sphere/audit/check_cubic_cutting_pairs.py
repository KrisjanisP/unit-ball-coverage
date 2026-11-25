"""Finite exact controls for the full-circle cutting argument, not a proof.

Run: python3 audit/check_cubic_cutting_pairs.py
     python3 -O audit/check_cubic_cutting_pairs.py

All circles have rational centers and positive rational squared radii. The
only parents here are open rational rectangles; this is not a range oracle
for the circular-branch cells or arbitrary query parameters in the note.
"""

from fractions import Fraction as F
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def circle(x, y, r2):
    c = (F(x), F(y), F(r2))
    check(c[2] > 0, "positive squared radius")
    return c


def rect(left, right, bottom, top):
    box = tuple(map(F, (left, right, bottom, top)))
    check(box[0] < box[1] and box[2] < box[3], "nonempty rectangle")
    return box


def sign(x):
    return (x > 0) - (x < 0)


def surd_sign(a, b, d):
    """Sign of a + b sqrt(d), avoiding squaring until signs permit it."""
    check(d >= 0, "real radical")
    if not b or not d:
        return sign(a)
    if not a:
        return sign(b)
    if sign(a) == sign(b):
        return sign(a)
    return sign(a) * sign(a * a - b * b * d)


def pair_points(c, e):
    """Distinct-circle contacts as (x0, x1, y0, y1, d), x=x0+x1 sqrt(d)."""
    check(c != e, "coincident supports have no finite contact list")
    x, y, r2 = c
    u, v, s2 = e
    dx, dy = u - x, v - y
    dist2 = dx * dx + dy * dy
    if not dist2:
        return ()
    k = (r2 - s2 + dist2) / (2 * dist2)
    height2_over_dist2 = (r2 - k * k * dist2) / dist2
    if height2_over_dist2 < 0:
        return ()
    base_x, base_y = x + k * dx, y + k * dy
    signs = (1,) if height2_over_dist2 == 0 else (-1, 1)
    return tuple((base_x, -sgn * dy, base_y, sgn * dx, height2_over_dist2)
                 for sgn in signs)


def inside(point, box):
    x, bx, y, by, d = point
    left, right, bottom, top = box
    return (surd_sign(x - left, bx, d) > 0
            and surd_sign(right - x, -bx, d) > 0
            and surd_sign(y - bottom, by, d) > 0
            and surd_sign(top - y, -by, d) > 0)


def on_circle(point, c):
    x, bx, y, by, d = point
    u, v, r2 = c
    rational = (x - u) ** 2 + (y - v) ** 2 + (bx * bx + by * by) * d - r2
    radical = 2 * ((x - u) * bx + (y - v) * by)
    return surd_sign(rational, radical, d) == 0


def conflict(c, box):
    """Whether a full circle meets the open rectangle, via distance range."""
    x, y, r2 = c
    l, r, b, t = box
    dx = max(l - x, F(0), x - r)
    dy = max(b - y, F(0), y - t)
    min2 = dx * dx + dy * dy
    max2 = max((x - a) ** 2 + (y - z) ** 2 for a in (l, r) for z in (b, t))
    # The nearest point is attained in the open rectangle only at the center.
    min_attained = l < x < r and b < y < t
    return (r2 > min2 or (r2 == min2 and min_attained)) and r2 < max2


def kernel(c, e, box):
    return c != e and any(inside(p, box) for p in pair_points(c, e))


def pairs(circles, box):
    return sum(kernel(a, b, box) for a, b in combinations(circles, 2))


def density(slots, box):
    n = len(slots)
    return F(sum(kernel(a, b, box) for a in slots for b in slots), 2 * n * n)


def disjoint(a, b):
    return a[1] <= b[0] or b[1] <= a[0] or a[3] <= b[2] or b[3] <= a[2]


def geometry_controls():
    check(surd_sign(-1, 1, 1) == 0 and surd_sign(1, -1, 2) == -1
          and surd_sign(-1, 1, 2) == 1 and surd_sign(3, -1, 4) == 1,
          "sign-safe quadratic comparisons")
    a, b = circle(0, 0, 1), circle(1, 0, 1)
    both = rect(0, 2, -2, 1)
    upper = rect(0, 1, 0, 2)
    lower = rect(F(1, 4), F(3, 4), -2, 0)
    pts = pair_points(a, b)
    check(len(pts) == 2 and sum(inside(p, both) for p in pts) == 2,
          "two irrational contacts in asymmetric parent")
    check(pairs([a, b], both) == 1, "two contacts are one pair")
    check(disjoint(upper, lower) and pairs([a, b], upper) == 1
          and pairs([a, b], lower) == 1, "one pair charged in two parents")
    tangent = circle(2, 0, 1)
    check(len(pair_points(a, tangent)) == 1, "tangency is a single contact")
    check(pairs([a, tangent], rect(0, 2, -1, 1)) == 1,
          "interior tangent counted")
    check(pairs([a, tangent], rect(1, 3, -1, 1)) == 0,
          "wall tangent excluded")
    check(len(pair_points(a, circle(0, 0, 4))) == 0, "concentric disjoint")
    third = circle(F(1, 2), 0, F(3, 4))
    check(all(len(pair_points(c, e)) == 2
              and all(inside(p, both) for p in pair_points(c, e))
              for c, e in combinations([a, b, third], 2)),
          "three circles concurrent at both contacts")
    check(all(on_circle(p, third) for p in pts), "verify actual triple concurrence")
    check(all(on_circle(p, a) and on_circle(p, b) for p in pts),
          "quadratic contacts satisfy both circle equations")
    check(not any(inside(p, rect(F(1, 2), 2, -2, 2)) for p in pts),
          "irrational contacts on a rational vertical wall are excluded")
    tiny = circle(F(1, 10), F(-1, 10), F(1, 10000))
    cell = rect(-1, 2, -2, 1)
    check(conflict(tiny, cell), "contained circle is a conflict")
    check(F(1, 100) < min(F(1, 10) + 1, 2 - F(1, 10),
                           F(-1, 10) + 2, 1 - F(-1, 10)),
          "tiny circle has no side intersection")
    check(not conflict(circle(2, 0, 1), rect(-1, 1, -1, 1)),
          "circle touching only a wall is not a conflict")
    circles = [a, b, third, tangent, tiny]
    parents = [upper, lower, rect(2, 4, -2, 2), rect(-3, 0, -2, 2)]
    check(all(disjoint(p, q) for p, q in combinations(parents, 2)),
          "global-charge parents disjoint")
    total = sum(pairs(circles, p) for p in parents)
    check(total <= 2 * len(circles) * (len(circles) - 1) // 2,
          "per-level global pair charge")
    return total


def sampling_controls():
    supports = [circle(0, 0, 1), circle(1, 0, 1),
                circle(F(1, 2), 0, F(3, 4)), circle(2, 0, 1),
                circle(5, 0, 1)]
    box = rect(-2, 4, -2, 2)
    # Five distinct supports padded to eight by duplicating three distinct slots.
    mu = supports + supports[:3]
    nu = [supports[i] for i in (0, 0, 1, 3)]
    check(len(set(supports)) == 5 and len(mu) == 8 and len(nu) == 4,
          "padded and compressed bags")
    check(all(conflict(c, box) for c in supports[:4])
          and not conflict(supports[4], box), "local support filter")
    # Use a larger rectangle so that all five supports are parent conflicts.
    box = rect(-2, 7, -2, 2)
    check(all(conflict(c, box) for c in supports), "all supports conflict")
    errors = []
    for q in supports:
        pm = F(sum(kernel(q, c, box) for c in mu), len(mu))
        pn = F(sum(kernel(q, c, box) for c in nu), len(nu))
        errors.append(abs(pm - pn))
    eta = max(errors)
    dm, dn = density(mu, box), density(nu, box)
    p = pairs(supports, box)
    check(eta > 0 and abs(dn - dm) > 0, "nonzero V and density discrepancy")
    check(abs(dn - dm) <= eta, "symmetric density discrepancy")
    check(dm <= F(4 * p, len(supports) ** 2), "padded density bound")
    check(all(not kernel(c, c, box) for c in supports), "no self-pairs")
    # Enumerate position tuples, not distinct supports; duplicates remain positions.
    t = 3
    counts = []
    duplicate_case = False
    for indices in product(range(len(nu)), repeat=t):
        sample = [nu[i] for i in indices]
        count = sum(kernel(sample[i], sample[j], box)
                    for i, j in combinations(range(t), 2))
        counts.append(count)
        if sample[0] == sample[1] and kernel(sample[0], sample[2], box):
            check(count == 2, "duplicate positions give two non-self pair hits")
            duplicate_case = True
    expectation = F(sum(counts), len(counts))
    check(duplicate_case and expectation == t * (t - 1) * dn,
          "exact tuple expectation with replacement")
    return eta, dm, dn, p, expectation


def main():
    total = geometry_controls()
    eta, dm, dn, p, expectation = sampling_controls()
    print(f"PASS exact rectangle geometry; disjoint-parent pair sum={total}")
    print(f"PASS restricted V discrepancy={eta}, D(mu)={dm}, D(nu)={dn}, P={p}")
    print(f"PASS exhaustive 4^3 position tuples: expected pair count={expectation}")
    print("Finite fixtures only; no arbitrary range oracle or asymptotic claim.")


if __name__ == "__main__":
    main()
