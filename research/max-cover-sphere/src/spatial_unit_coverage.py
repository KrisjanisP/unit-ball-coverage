"""Exact rational-input 3D reference solver using actual stopped-circle splits.

``solve(points)`` returns (count, centre, tuple of original zero-based indices).
``centre`` stores three exact homogeneous coordinates over a two-root tower
and a positive common denominator; ``centre.covers(p)`` tests original
Euclidean membership. No oracle or perturbation is used by the solver.

Default: budget-checked stopped cuts with a deterministic root restart.
``method='sweep'`` substitutes whole-rim sorting using the same exact kernel
and lift. Python rational and radical-predicate costs are not unit-time
real-RAM operations.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import groupby

from cutting_column_exact import Circle, _add, _neg, _mul, _one_root_sign
from stopped_circle_depth import solve as planar_depth
from whole_rim_depth import solve as sweep_depth
from cutting_trace_catalogue import paper_selector, sufficient_rho


def _dot(a, b):
    return sum((x*y for x, y in zip(a, b)), F(0))


def _subvec(a, b):
    return tuple(x-y for x, y in zip(a, b))


class _Tower:
    """Represent (a+b sqrt(q)) + (c+d sqrt(q)) sqrt(s), including zero roots."""
    def __init__(self, q, s):
        self.q, self.s = q, s

    def scalar(self, x):
        return ((F(x), F(0)), (F(0), F(0)))

    def add(self, a, b):
        return _add(a[0], b[0]), _add(a[1], b[1])

    def sub(self, a, b):
        return self.add(a, (_neg(b[0]), _neg(b[1])))

    def mul(self, a, b):
        m = lambda x, y: _mul(x, y, self.q)
        return (_add(m(a[0], b[0]), m(m(a[1], b[1]), self.s)),
                _add(m(a[0], b[1]), m(a[1], b[0])))

    def sum(self, values):
        total = self.scalar(0)
        for value in values:
            total = self.add(total, value)
        return total

    def sign(self, a):
        return _one_root_sign(a[0], a[1], self.s, self.q)


@dataclass(frozen=True)
class Centre:
    base_root_squared: F
    upper_root_squared: tuple
    numerators: tuple
    denominator: tuple

    @classmethod
    def rational(cls, point):
        t = _Tower(F(0), (F(0), F(0)))
        return cls(t.q, t.s, tuple(t.scalar(x) for x in point), t.scalar(1))

    def covers(self, point):
        if len(point) != 3:
            raise ValueError("expected a three-dimensional point")
        t = _Tower(self.base_root_squared, self.upper_root_squared)
        diffs = (t.sub(n, t.mul(t.scalar(x), self.denominator)) for n, x in zip(self.numerators, point))
        return t.sign(t.sub(t.sum(t.mul(v, v) for v in diffs),
                            t.mul(self.denominator, self.denominator))) <= 0

    @classmethod
    def from_plane(cls, anchor, pole, point):
        x, y = point
        t = _Tower(x.q, y.radicand)
        xx = ((x.h, x.v), (F(0), F(0)))
        yy = ((y.base, F(0)), (F(y.sgn), F(0)))
        z = t.add(t.mul(xx, xx), t.mul(yy, yy))
        den = t.add(t.scalar(1), z)
        if t.sign(den) <= 0:
            raise ArithmeticError("nonpositive stereographic denominator")
        xyz = (t.add(xx, xx), t.add(yy, yy), t.sub(z, t.scalar(1)))
        w = _subvec(pole, (0, 0, 1))
        ww = _dot(w, w)
        if ww:
            dot = t.sum(t.mul(t.scalar(k), v) for k, v in zip(w, xyz))
            xyz = tuple(t.sub(v, t.mul(t.scalar(2*k/ww), dot)) for k, v in zip(w, xyz))
        nums = tuple(t.add(v, t.mul(t.scalar(p), den)) for v, p in zip(xyz, anchor))
        return cls(t.q, t.s, nums, den)


def _pole(regular):
    """Avoid circle and line boundaries in a preliminary north chart."""
    north = (F(0), F(0), F(1))
    if all(a[2] != b for a, b, _ in regular):
        return north
    right = F(0)
    for (u, v, w), b, _ in regular:
        if w == b and not v:  # vertical line: u*x = b
            right = max(right, F(b)/u)
    x, top = right+1, F(0)
    for a, b, _ in regular:
        u, v, w = a
        lead = w-b
        if lead:
            r2 = (_dot(a, a)-b*b)/(lead*lead)
            top = max(top, -F(v)/lead+1+r2)
        elif v:  # nonvertical line: u*x + v*y = b
            top = max(top, (b-u*x)/v)
    y = top+1
    z = x*x+y*y
    return (2*x/(1+z), 2*y/(1+z), (z-1)/(1+z))


def _disks(regular, pole):
    w = _subvec(pole, (0, 0, 1))
    ww = _dot(w, w)
    records = []
    for v, b, weight in regular:
        k = 2*_dot(w, v)/ww if ww else F(0)
        a = tuple(x-k*y for x, y in zip(v, w))
        lead = a[2]-b
        c = Circle(-a[0]/lead, -a[1]/lead, (_dot(a, a)-b*b)/(lead*lead))
        records.append((c, weight if lead < 0 else 0, weight if lead > 0 else 0))
    return records


def _trial_sample(cell, circles, box, rho):
    # Evenly spaced order statistics; admissibility is checked geometrically.
    k = len(circles)
    n = min(rho, k - k//rho)
    ordered = sorted(circles, key=lambda c: (c.x, c.y, c.r2))
    return tuple(ordered[(2*i+1)*k//(2*n)] for i in range(n))


def solve(points, *, method='cutting', rho=3, leaf_size=4, stats=None, schedule=None):
    """Return (count, centre, indices) for exact rational input.

    'box-cut' and 'fast-sweep' share a packed integer kernel and incumbent
    across anchors. 'box-cut' tries spatial filtering before the stopped-cut
    fallback; 'fast-sweep' sorts the same projected rims.
    ``rho`` sets the cheap trial's level thresholds. On rejection the cutting
    method starts afresh with the conservative net construction. ``adaptive``
    names the unchecked singleton-split experiment. An explicit legacy
    ``schedule(supports)`` still selects the prescribed-splits consumer.
    A supplied Counter records work across all anchors.
    """
    if method not in ('cutting', 'sweep', 'adaptive', 'box-cut', 'box-leaf', 'fast-sweep') or (schedule is not None and method != 'cutting'):
        raise ValueError("choose one planar method or an explicit schedule")
    if type(rho) is not int or rho < 2 or type(leaf_size) is not int or leaf_size < 1:
        raise ValueError("rho must be >= 2 and leaf_size >= 1 (integers)")
    if method in ('box-cut', 'box-leaf', 'fast-sweep'):
        from spatial_fast import solve as packed_solve
        return packed_solve(points, method=method, rho=rho, stats=stats)
    totals = Counter() if stats is None else stats
    original = [tuple(map(F, p)) for p in points]
    if any(len(p) != 3 for p in original):
        raise ValueError("expected three coordinates per point")
    if not original:
        return 0, Centre.rational((0, 0, 0)), ()
    sites = [(p, sum(1 for _ in group)) for p, group in groupby(sorted(original))]
    best, winner = -1, None

    def consider(centre):
        nonlocal best, winner
        count = sum(w for p, w in sites if centre.covers(p))
        if count > best:
            best, winner = count, centre
        return count

    for p, weight in sites:
        regular = []
        for q, w in sites:
            v = _subvec(q, p)
            n2 = _dot(v, v)
            if n2 == 4:
                consider(Centre.rational(tuple(x+y/2 for x, y in zip(p, v))))
            elif 0 < n2 < 4:
                regular.append((v, n2/2, w))
        pole = _pole(regular)
        consider(Centre.rational(tuple(x+y for x, y in zip(p, pole))))
        records = _disks(regular, pole)
        if schedule is not None:
            supports = tuple(dict.fromkeys(c for c, _, _ in records))
            value, pt, detail = planar_depth(records, schedule(supports))
        elif method == 'sweep':
            value, pt, detail = sweep_depth(records)
        elif method == 'adaptive':
            value, pt, detail = planar_depth(records, leaf_size=leaf_size)
        else:
            proof_rho = sufficient_rho()
            value, pt, detail = planar_depth(
                records, rho=rho, cell_budget=64,
                selector=lambda cell, cs, box: _trial_sample(cell, cs, box, rho),
                fallback_rho=proof_rho, fallback_selector=paper_selector(proof_rho, totals))
        totals['anchors'] += 1
        totals['regular_caps'] += len(records)
        for key, val in detail.items():
            if key.startswith(('max_', 'deepest_', 'trial_max_', 'trial_deepest_')):
                totals[key] = max(totals.get(key, 0), val)
            else:
                totals[key] += val
        actual = consider(Centre.from_plane(p, pole, pt))
        if actual < weight+value:
            raise ArithmeticError("inverse projection lost covered weight")
    indices = tuple(i for i, p in enumerate(original) if winner.covers(p))
    if len(indices) != best:
        raise ArithmeticError("original index count disagrees with best score")
    return best, winner, indices
