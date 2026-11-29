"""Exact x-monotone whole-rim sorting baseline for packed circles.

Only strict improvements over the external floor are returned as witnesses.
All open arcs are dominated by their closed endpoints for nonnegative weights.
"""
from collections import Counter
from functools import cmp_to_key
from math import gcd, isqrt

from packed_circle import (axis, contacts, extreme, rational_point, side_on,
                           coord_cmp, cmp_x, outer_box)


def _bucket(p):
    """Exact floor of 2**20 times the abscissa; exact cmp_x breaks collisions."""
    a, b = p.x0 << 20, p.x1 << 20
    rad = b*b*p.q
    s = isqrt(rad)
    return (a + s if b >= 0 else a - s - (s*s != rad)) // p.den


def _supports(rims):
    """Normalize and aggregate inputs not already grouped by the caller."""
    # Aggregate coincident supports, including records with both weights.
    grouped = {}
    for rim in rims:
        if any(type(w) is not int or w < 0 for w in (rim.wi, rim.wo)):
            raise ValueError('expected nonnegative integer weights')
        g = gcd(gcd(rim.a, rim.b), gcd(rim.c, rim.d))
        key = tuple(v // g for v in (rim.a, rim.b, rim.c, rim.d))
        if key in grouped:
            h, i, o = grouped[key]
            grouped[key] = h, i + rim.wi, o + rim.wo
        else:
            grouped[key] = rim, rim.wi, rim.wo
    return tuple(grouped.values())


def solve(rims, *, floor=-1, stats=None, grouped=False):
    counts = Counter() if stats is None else stats
    supports = tuple((r, r.wi, r.wo) for r in rims) if grouped else _supports(rims)
    counts['supports'] += len(supports)
    best, witness = floor, None

    def report(value, point):
        nonlocal best, witness
        if value > best:
            best, witness = value, point

    # A point strictly outside every support also handles the empty family.
    xmin, xmax, ymin, ymax, den = outer_box(tuple(h for h, _, _ in supports))
    probe = rational_point(xmax + den, ymax + den, den)
    report(sum(o for _, _, o in supports), probe)
    total = sum(i + o for _, i, o in supports)

    for n, (h, wi, wo) in enumerate(supports):
        if total <= best:
            counts['pruned_rims'] += 1
            continue
        left, right = extreme(h, -1), extreme(h, 1)
        endpoints = [wi + wo, wi + wo]
        current = [wi + wo, wi + wo]  # lower and upper right-hand germs
        events = [[], []]
        upper = total
        for k, (j, i, o) in enumerate(supports):
            if n == k:
                continue
            line = axis(h, j)
            counts['pairs'] += 1
            sl, sr = side_on(left, line), side_on(right, line)
            endpoints[0] += i * (sl <= 0) + o * (sl >= 0)
            endpoints[1] += i * (sr <= 0) + o * (sr >= 0)
            hits = contacts(h, line)
            counts['contact_calls'] += 1
            # A noncontacting support is constant on the entire rim.
            if not hits:
                upper -= o if sl < 0 else i
                if upper <= best:
                    break
            if sl:
                germs = (sl, sl)
            else:
                L, M, _ = line
                if M:
                    s = (M > 0) - (M < 0)
                    germs = (-s, s)
                else:
                    s = (L > 0) - (L < 0)
                    germs = (s, s)
            for branch in (0, 1):
                current[branch] += i if germs[branch] < 0 else o
            for p in hits:
                branch = coord_cmp(p, 1, -h.c, 2*h.a)
                if branch:  # At centre height it is one of the two closed extrema.
                    events[branch > 0].append((_bucket(p), p, k, len(hits) == 2, germs[branch > 0]))
        counts['upper_bounds'] += 1
        if upper <= best:
            counts['pruned_rims'] += 1
            continue
        report(endpoints[0], left)
        report(endpoints[1], right)
        for branch in (0, 1):
            if not events[branch]:
                continue
            counts['sorts'] += 1
            counts['events'] += len(events[branch])
            ordered = sorted(events[branch], key=lambda ev: ev[0])
            # Never identify different contacts merely because their keys
            # coincide; most comparisons cost just an integer comparison.
            i = 0
            while i < len(ordered):
                j = i+1
                while j < len(ordered) and ordered[i][0] == ordered[j][0]:
                    j += 1
                if j > i+1:
                    ordered[i:j] = sorted(ordered[i:j], key=cmp_to_key(lambda a,b: cmp_x(a[1], b[1])))
                    counts['bucket_collision_events'] += j-i
                i = j
            signs = {}
            pos = 0
            while pos < len(ordered):
                end = pos + 1
                while end < len(ordered) and ordered[pos][0] == ordered[end][0] and cmp_x(ordered[pos][1], ordered[end][1]) == 0:
                    end += 1
                closed = current[branch]
                for _, _, k, _, initial in ordered[pos:end]:
                    s = signs.get(k, initial)
                    _, i, o = supports[k]
                    closed += o if s < 0 else i
                report(closed, ordered[pos][1])
                for _, _, k, transverse, initial in ordered[pos:end]:
                    if transverse:
                        s = signs.get(k, initial)
                        _, i, o = supports[k]
                        current[branch] += (o - i) if s < 0 else (i - o)
                        signs[k] = -s
                    counts['event_updates'] += 1
                counts['event_groups'] += 1
                pos = end
    return best, witness
