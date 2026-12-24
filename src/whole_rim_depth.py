"""Exact whole-circle sorting and sweep for nonnegative signed disk weights.

The sweep sorts contacts separately on each x-monotone semicircle. Closed
weights make every open arc no better than either endpoint, so witnesses need
only be reported at contacts and extrema, plus a point in the unbounded face.
Arithmetic is exact; the O(m^2 log m) bound counts real-RAM operations, not
the bit cost of the rational and surd kernel.
"""
from collections import Counter
from itertools import groupby

from cutting_column_exact import (X, _one_root_sign, constant_y, contacts,
                                  extrema, height, member_sign)


def _transverse(c, d, x, y):
    """Whether the two circle tangents at this contact are different."""
    a, b = c.y - d.y, d.x - c.x
    return _one_root_sign(
        (a*x.h + b*y.base + c.x*d.y - d.x*c.y, a*x.v),
        (b*y.sgn, 0), y.radicand, x.q) != 0


def _rim_germ(c, d, branch, x, y):
    """Sign of d's power immediately to the right on c's branch."""
    s = member_sign(d, x, y)
    if s:
        return s
    if y == c.y:
        delta = c.y - d.y
        return ((delta > 0) - (delta < 0))*branch if delta else (
            (c.x > d.x) - (c.x < d.x))
    a, b = d.y - c.y, c.x - d.x
    derivative = _one_root_sign(
        (a*x.h + b*y.base + d.x*c.y - c.x*d.y, a*x.v),
        (b*y.sgn, 0), y.radicand, x.q)
    if derivative:
        return derivative * branch
    delta = c.y - d.y
    return -((delta > 0) - (delta < 0))*branch


def solve(records, *, stats=None):
    """Return (maximum, exact (X,Y) witness, Counter).

    Each record is (Circle, inside, outside), with nonnegative integer
    weights. Both weights apply on the boundary. Equal supports are grouped.
    If supplied, ``stats`` is incremented in place and returned.
    """
    counts = Counter() if stats is None else stats
    weights = {}
    for c, inside, outside in records:
        if any(type(w) is not int or w < 0 for w in (inside, outside)):
            raise ValueError("expected nonnegative integer weights")
        i, o = weights.get(c, (0, 0))
        weights[c] = i + inside, o + outside
    circles = tuple(weights)
    counts['supports'] += len(circles)
    box = max((abs(c.x) + c.r2 + 2 for c in circles), default=0)
    x = X(box)
    best, point = sum(o for _, o in weights.values()), (x, constant_y(x, 0))

    def report(value, pt):
        nonlocal best, point
        if value > best:
            best, point = value, pt

    for c in circles:
        left, right = extrema(c)
        for branch in (-1, 1):
            counts['semicircles'] += 1
            # The left endpoint and the immediate right-hand germ.
            yl = height(c, branch, left)
            current = sum(weights[c])
            endpoint = current
            sides = {}
            events = []
            for d in circles:
                if d == c:
                    continue
                i, o = weights[d]
                s = member_sign(d, left, yl)
                counts['baseline_memberships'] += 1
                endpoint += i*(s <= 0) + o*(s >= 0)
                if not s:
                    s = _rim_germ(c, d, branch, left, yl)
                sides[d] = s
                current += i if s < 0 else o
                for xx, _ in groupby(sorted(contacts(c, d))):
                    if left < xx < right:
                        yy = height(c, branch, xx)
                        if member_sign(d, xx, yy) == 0:
                            events.append((xx, d, yy))
            report(endpoint, (left, yl))
            events.sort(key=lambda e: e[0])
            counts['events'] += len(events)
            for xx, group in groupby(events, key=lambda e: e[0]):
                group = list(group)
                # Equal x can contain contacts at different heights on this
                # branch only if the heights coincide, since it is a graph.
                yy = group[0][2]
                closed = current
                for _, d, _ in group:
                    i, o = weights[d]
                    closed += o if sides[d] < 0 else i
                report(closed, (xx, yy))
                for _, d, _ in group:
                    if _transverse(c, d, xx, yy):
                        i, o = weights[d]
                        current += (o - i) if sides[d] < 0 else (i - o)
                        sides[d] = -sides[d]
                    counts['event_updates'] += 1
                counts['event_groups'] += 1
            yr = height(c, branch, right)
            # A seam can contain arbitrary multiway contacts.
            value = sum(weights[c])
            for d in circles:
                if d != c:
                    s = member_sign(d, right, yr)
                    i, o = weights[d]
                    value += i*(s <= 0) + o*(s >= 0)
                    counts['endpoint_memberships'] += 1
            report(value, (right, yr))
    return best, point, counts
