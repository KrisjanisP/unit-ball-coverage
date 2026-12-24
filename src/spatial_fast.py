"""Common rational-input frontend for the integer cutting and sweep trials.

Both methods get exactly the same chart, initial witnesses, anchor order,
incumbent and output contract. All decisions are over integers or rationals.
Neither guesses contacts from floating-point angles.
"""
from collections import Counter
from fractions import Fraction
from itertools import groupby
from math import gcd, isqrt, lcm

from cutting_column_exact import Circle
from cutting_trace_catalogue import paper_selector, sufficient_rho
from packed_circle import Rim, from_records, sign1
from spatial_unit_coverage import Centre, _disks, _pole, _trial_sample
from stopped_circle_depth import solve as stopped_depth


def _fractions(point):
    return tuple(x if isinstance(x, Fraction) else Fraction(x) for x in point)


def _scaled(point):
    f = _fractions(point)
    scale = lcm(*(x.denominator for x in f))
    return tuple(x.numerator*(scale//x.denominator) for x in f), scale


class PackedCentre(Centre):
    """A normal Centre with just one quadratic root and integer coefficients."""
    __slots__ = ()

    def covers_scaled(self, p, scale):
        (a, b), _ = self.denominator
        q = self.base_root_squared
        u = -(scale*scale)*(a*a + q*b*b)
        v = -(scale*scale)*a*b
        for pi, ((c, d), _) in zip(p, self.numerators):
            x, y = scale*c - pi*a, scale*d - pi*b
            u += x*x + q*y*y
            v += x*y
        return sign1(u, 2*v, q) <= 0

    def covers(self, point):
        if len(point) != 3:
            raise ValueError("expected three coordinates per point")
        p, scale = _scaled(point)
        return self.covers_scaled(p, scale)


def _centre(q, nums, den):
    if q:
        r = isqrt(q)
        if r*r == q:
            nums = [(a + r*b, 0) for a, b in nums]
            den, q = (den[0] + r*den[1], 0), 0
    g = gcd(*den, *(k for pair in nums for k in pair))
    pair = lambda a, b: ((a//g, b//g), (0, 0))
    return PackedCentre(q, (0, 0), tuple(pair(a, b) for a, b in nums), pair(*den))


def _rational(p, den):
    return _centre(0, [(x, 0) for x in p], (den, 0))


def _lift(p, scale, pole, mark):
    x, y, u, v, q, d = mark.x0, mark.y0, mark.x1, mark.y1, mark.q, mark.den
    z0, z1 = x*x + y*y + q*(u*u + v*v), 2*(x*u + y*v)
    den = (z0 + d*d, z1)
    nums = [(2*d*x, 2*d*u), (2*d*y, 2*d*v), (z0 - d*d, z1)]
    w, h = _scaled(pole)
    w = w[0], w[1], w[2]-h
    w2 = sum(t*t for t in w)
    if w2:
        proj0 = sum(t*a for t, (a, b) in zip(w, nums))
        proj1 = sum(t*b for t, (a, b) in zip(w, nums))
        nums = [(w2*a-2*t*proj0, w2*b-2*t*proj1) for t, (a, b) in zip(w, nums)]
        den = w2*den[0], w2*den[1]
    nums = [(scale*a + t*den[0], scale*b + t*den[1]) for t, (a, b) in zip(p, nums)]
    return _centre(q, nums, (scale*den[0], scale*den[1]))


def _pole_choices(regular, scale):
    """Choose the coordinate pole with largest minimum normalized rim clearance.

    Also return the best feasible direction amongst these six. None means
    every axis pole lies on at least one rim and a general chart is needed.
    """
    chart, clearance, best_pole, score = None, (-1, 1), None, -1
    for i, s in ((2, 1), (2, -1), (0, 1), (0, -1), (1, 1), (1, -1)):
        a, b, depth = None, 1, 0
        for delta, n2, weight in regular:
            lead = 2*scale*s*delta[i] - n2
            if lead >= 0:
                depth += weight
            h = lead*lead
            if a is None or h*b < a*n2:
                a, b = h, n2
        if depth > score:
            best_pole, score = (i, s), depth
        if a and a*clearance[1] > clearance[0]*b:
            chart, clearance = (i, s), (a, b)
    return chart, best_pole, score


def _direction(i, s):
    return tuple(s if k == i else 0 for k in range(3))


def _project(regular, scale, chart):
    if chart is None:
        caps = [(tuple(Fraction(t, scale) for t in v), Fraction(n2, 2*scale*scale), w)
                for v, n2, w in regular]
        pole = _pole(caps)
        return pole, from_records(_disks(caps, pole))
    i, s = chart
    weights = {}
    for (x, y, z), n2, weight in regular:
        if i == 2:
            z *= s
        elif i == 1:
            y, z = s*z, s*y
        else:
            x, z = s*z, s*x
        a, b, c, d = 2*scale*z-n2, 4*scale*x, 4*scale*y, -2*scale*z-n2
        signed_gcd = gcd(a, b, c, d)*(1 if a > 0 else -1)
        key = a//signed_gcd, b//signed_gcd, c//signed_gcd, d//signed_gcd
        inside, outside = weights.get(key, (0, 0))
        weights[key] = inside + (weight if a < 0 else 0), outside + (weight if a > 0 else 0)
    return _direction(i, s), tuple(Rim(a,b,c,d,b*b+c*c-4*a*d,*wt)
                                    for (a,b,c,d),wt in weights.items())


def _paper_fallback(rims, rho, counts):
    records = [(Circle(Fraction(-r.b, 2*r.a), Fraction(-r.c, 2*r.a),
                       Fraction(r.rad, 4*r.a*r.a)), r.wi, r.wo) for r in rims]
    proof_rho = sufficient_rho()
    val, pt, detail = stopped_depth(records, rho=rho, cell_budget=64,
                                   selector=lambda cell, cs, box: _trial_sample(cell, cs, box, rho),
                                   fallback_rho=proof_rho, fallback_selector=paper_selector(proof_rho, counts))
    counts['paper_fallbacks'] += 1
    counts.update({'paper_'+k: v for k,v in detail.items()})
    return val, pt


def solve(points, *, method, rho, stats):
    from packed_rim_sweep import solve as sweep
    from packed_box_cut import solve as boxes, TrialBudgetExceeded

    counts = Counter() if stats is None else stats
    original = [_fractions(p) for p in points]
    if any(len(p) != 3 for p in original):
        raise ValueError("expected three coordinates per point")
    if not original:
        return 0, _rational((0, 0, 0), 1), ()
    scale = lcm(*(v.denominator for p in original for v in p))
    pts = [tuple(t.numerator*(scale//t.denominator) for t in p) for p in original]
    sites = [(p, sum(1 for _ in g)) for p, g in groupby(sorted(pts))]
    k2 = scale*scale
    best, winner = 0, None

    def keep_rational(v, den, score=None):
        """v/den is a centre in grid units, hence v/(den*scale) in input units."""
        nonlocal best, winner
        if score is None:
            x,y,z = v
            bound = den*den*k2
            score = sum(w for (a,b,c),w in sites
                        if (den*a-x)**2+(den*b-y)**2+(den*c-z)**2 <= bound)
        if score > best:
            best, winner = score, _rational(v, den*scale)

    def relatives(p):
        px, py, pz = p
        for (a,b,c), w in sites:
            dx,dy,dz = a-px,b-py,c-pz
            yield (dx,dy,dz), dx*dx+dy*dy+dz*dz, w

    # Both optimizers start with the same actual covered counts, not a guessed
    # target. Avoid an O(n²) neighbour table: recompute one row when admitted.
    order = []
    for p,w in sites:
        near = possible = 0
        sx = sy = sz = 0
        for (dx,dy,dz), n2, wt in relatives(p):
            if n2 <= 4*k2:
                possible += wt
            if n2 <= k2:
                near += wt
                sx += dx*wt
                sy += dy*wt
                sz += dz*wt
        keep_rational(p, 1, near)
        if sx or sy or sz:
            keep_rational((p[0]*near+sx,p[1]*near+sy,p[2]*near+sz), near)
        order.append((-near, -possible, p, w))
    counts['seed_count'] += best
    for _, neg_upper, p, w in sorted(order):
        counts['anchors'] += 1
        if -neg_upper <= best:
            counts['anchor_bound_skips'] += 1
            continue
        reg = []
        for v,n2,wt in relatives(p):
            if n2 == 4*k2:
                keep_rational(tuple(2*a+b for a,b in zip(p,v)), 2)
            elif 0 < n2 < 4*k2:
                reg.append((v,n2,wt))
        if w+sum(t[2] for t in reg) <= best:
            counts['regular_bound_skips'] += 1
            continue
        chart, direction, depth = _pole_choices(reg, scale)
        if w+depth > best:
            v = _direction(*direction)
            keep_rational(tuple(a+scale*b for a,b in zip(p,v)), 1)
        if best == len(pts):
            break
        pole, rims = _project(reg, scale, chart)
        if chart is None:
            counts['general_charts'] += 1
            north, den = _scaled(pole)
            keep_rational(tuple(den*a+scale*b for a,b in zip(p,north)), den)
        # All singleton witnesses were handled above. The omitted chart pole
        # was tested among the six directions or explicitly in the general case.
        floor = best-w
        counts['projected_anchors'] += 1
        counts['regular_caps'] += len(reg)
        detail = Counter()
        slow = False
        if method == 'fast-sweep':
            value, pt = sweep(rims, floor=floor, stats=detail, grouped=True)
        else:
            try:
                value, pt = boxes(rims, floor=floor, stats=detail, split=method != 'box-leaf')
            except TrialBudgetExceeded:
                value, pt = _paper_fallback(rims, rho, detail)
                slow = True
        for k,v in detail.items():
            if k.startswith('max_'):
                counts[k] = max(counts[k], v)
            else:
                counts[k] += v
        if value > floor:
            if pt is None:
                raise ArithmeticError("improvement needs a witness")
            if slow:
                c = Centre.from_plane(tuple(Fraction(t, scale) for t in p), pole, pt)
                actual = sum(wt for q,wt in sites if c.covers(tuple(Fraction(t, scale) for t in q)))
            else:
                c = _lift(p, scale, pole, pt)
                actual = sum(wt for q,wt in sites if c.covers_scaled(q, scale))
            if actual < w+value:
                raise ArithmeticError("projected improvement failed original-distance check")
            best, winner = actual, c
    ids = tuple(i for i,p in enumerate(original) if winner.covers(p))
    if len(ids) != best:
        raise ArithmeticError("final closed membership disagrees with optimum")
    return best, winner, ids
