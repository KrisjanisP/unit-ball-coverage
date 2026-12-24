"""Research prototype of the boundary-recursion algorithm (standard library only).

The proof is exact; this implementation uses floating-point tolerances and is NOT
a certified exact geometric kernel. Run: python3 solver.py < points.json
Input: a nonempty JSON array of equal-length coordinate arrays.
"""

import json
import math
import sys


EPS = 1e-9


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def orthogonal_basis(v):
    """Householder columns spanning v-perp; v is a unit vector."""
    k = len(v)
    sign = 1.0 if v[0] >= 0 else -1.0
    w = list(v)
    w[0] += sign
    norm2 = dot(w, w)
    return [
        tuple((1.0 if i == j else 0.0) - 2 * w[i] * w[j] / norm2
              for i in range(k))
        for j in range(1, k)
    ]


def depth(caps, u):
    return sum(dot(a, u) >= b - EPS for a, b in caps)


def circle_sweep(caps, base):
    """Maximum overlap of closed arcs, including singleton arcs.

    caps have unit normals and thresholds in (-1, 1]. The count just before
    angle zero includes wrapping arcs. At every equal-angle event: add starts,
    inspect the closed endpoint, then remove ends.
    """
    events = []
    count = base
    tau = 2 * math.pi
    for a, b in caps:
        phi = math.atan2(a[1], a[0])
        alpha = math.acos(max(-1.0, min(1.0, b)))
        start = (phi - alpha) % tau
        end = (phi + alpha) % tau
        # Identify the same geometric event on either side of the seam.
        if start < EPS or tau - start < EPS:
            start = 0.0
        if end < EPS or tau - end < EPS:
            end = 0.0
        if start > end:
            count += 1
        events.append((start, 1, 0))
        events.append((end, 0, 1))
    events.sort()
    best = base + depth(caps, (1.0, 0.0))
    angle = 0.0
    i = 0
    while i < len(events):
        theta = events[i][0]
        starts = ends = 0
        while i < len(events) and events[i][0] - theta <= EPS:
            starts += events[i][1]
            ends += events[i][2]
            i += 1
        count += starts
        if count > best:
            best, angle = count, theta
        count -= ends
    return best, (math.cos(angle), math.sin(angle))


def cap_maximum(caps, k):
    """Maximize sum [a.u >= b] on the unit sphere in R^k."""
    if k == 1:
        candidates = [(depth(caps, (s,)), (s,)) for s in (-1.0, 1.0)]
        return max(candidates, key=lambda result: result[0])

    base = 0
    proper = []
    for a, b in caps:
        norm = math.sqrt(dot(a, a))
        if norm <= EPS:
            base += b <= EPS
            continue
        threshold = b / norm
        if threshold <= -1.0 + EPS:
            base += 1
        elif threshold <= 1.0 + EPS:
            proper.append((tuple(x / norm for x in a), min(1.0, threshold)))

    if k == 2:
        return circle_sweep(proper, base)

    u0 = (1.0,) + (0.0,) * (k - 1)
    best, witness = base + depth(proper, u0), u0
    for index, (v, t) in enumerate(proper):
        if t >= 1.0:
            candidate, u = base + depth(proper, v), v
        else:
            basis = orthogonal_basis(v)
            radius = math.sqrt(max(0.0, 1.0 - t * t))
            restricted = [
                (tuple(radius * dot(a, axis) for axis in basis),
                 b - t * dot(a, v))
                for j, (a, b) in enumerate(proper) if j != index
            ]
            subcount, z = cap_maximum(restricted, k - 1)
            candidate = base + 1 + subcount
            u = tuple(t * v[i] + radius * sum(axis[i] * zi
                      for axis, zi in zip(basis, z)) for i in range(k))
        if candidate > best:
            best, witness = candidate, u
    return best, witness


def maximum_unit_ball(points):
    """Return (count, center). N must be positive, D >= 1."""
    if not points or not points[0]:
        raise ValueError("Supply at least one point of positive dimension")
    d = len(points[0])
    if any(len(p) != d or not all(math.isfinite(x) for x in p) for p in points):
        raise ValueError("Points must have equal dimensions and finite coordinates")
    if d == 1:
        values = sorted(p[0] for p in points)
        left = 0
        best, center = 0, None
        for right, x in enumerate(values):
            while x - values[left] > 2.0 + EPS:
                left += 1
            if right - left + 1 > best:
                best, center = right - left + 1, (values[left] + 1.0,)
        return best, center

    best, center = 0, None
    for p in points:
        caps = []
        for q in points:
            a = tuple(y - x for x, y in zip(p, q))
            caps.append((a, dot(a, a) / 2.0))
        count, u = cap_maximum(caps, d)
        if count > best:
            best = count
            center = tuple(x + y for x, y in zip(p, u))
    return best, center


if __name__ == "__main__":
    points = json.load(sys.stdin)
    count, center = maximum_unit_ball(points)
    print(json.dumps({"count": count, "center": center}))
