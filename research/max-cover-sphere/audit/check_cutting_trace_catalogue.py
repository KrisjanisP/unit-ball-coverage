"""Finite exact reference audit; not a proof of the general cutting catalogue.

U uses slabs inside (-10,10) x (-10,10). V uses all real centres
(t,0) of unit circles; every fixture rim and every contact is inside the
box in y. The affine lift deliberately permits (u,v) off v=u**2, so its
V masks are only required to contain the genuine geometric masks.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from time import perf_counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_trace_catalogue import affine_signs, catalogue
from cutting_column_exact import Circle


def check(ok, message):
    if not ok:
        raise AssertionError(message)


# Six ordered slots, not six distinct circles: equal radii, concentric
# circles, external/internal tangencies, and an exact duplicate at slot 4.
FIXTURE = ((F(0), F(1)), (F(2), F(1)), (F(0), F(2)),
           (F(3), F(1)), (F(0), F(1)), (F(-2), F(1, 2)))
BOUND = F(10)


def lift_u(slots):
    # Strict a<b and both slab walls strictly inside the bounding box.
    rows = [(0, -1, 1), (BOUND, 1, 0), (BOUND, -1, 0),
            (BOUND, 0, 1), (BOUND, 0, -1)]
    for x, r in slots:
        rows.extend(((x+r, -1, 0), (r-x, 0, 1)))
    out = set()
    for pos, neg in affine_signs(rows, 2):
        if pos & 31 != 31:
            continue
        out.add(sum(1 << i for i in range(len(slots))
                    if pos & (1 << (5+2*i)) and pos & (1 << (6+2*i))))
    return out


def u_oracle(slots, closed=False):
    # Events and two ordered interior probes per gap cover even a,b in the
    # same event-free interval. Boundary values themselves are also probed.
    events = sorted({-BOUND, BOUND} | {z for x, r in slots for z in (x-r, x+r)})
    probes = set(events[1:-1])
    for a, b in zip(events, events[1:]):
        probes.update(((2*a+b)/3, (a+2*b)/3))
    result = set()
    for a, b in combinations(sorted(probes), 2):
        if closed:
            # Deliberately wrong boundary convention, for control.
            result.add(sum(1 << i for i, (x, r) in enumerate(slots)
                           if a <= x+r and x-r <= b))
        else:
            result.add(sum(1 << i for i, (x, r) in enumerate(slots)
                           if a < x+r and x-r < b))
    return result


def lift_v(slots):
    rows = []
    for x, r in slots:
        # d^2 - (r-1)^2, (r+1)^2 - d^2, and u-x.
        rows.extend(((x*x-(r-1)**2, -2*x, 1),
                     ((r+1)**2-x*x, 2*x, -1), (-x, 1, 0)))
    out = set()
    for pos, neg in affine_signs(rows, 2):
        mask = 0
        for i, (x, r) in enumerate(slots):
            lower, upper, centre = (1 << (3*i+j) for j in range(3))
            if not (neg & (lower | upper)) and (r != 1 or (pos | neg) & centre):
                mask |= 1 << i
        out.add(mask)
    return out


def v_probes(slots):
    # |r-1| <= |t-x| <= r+1. All four endpoints are rational.
    events = sorted({x + sign*d for x, r in slots
                     for d in (abs(r-1), r+1) for sign in (-1, 1)})
    return events + [(a+b)/2 for a, b in zip(events, events[1:])] + [events[0]-1, events[-1]+1]


def v_mask(slots, t, strict=False):
    result = 0
    for i, (x, r) in enumerate(slots):
        d = abs(t-x)
        contact = abs(r-1) < d < r+1 if strict else abs(r-1) <= d <= r+1
        if contact and not (r == 1 and d == 0):
            result |= 1 << i
    return result


def v_oracle(slots, strict=False):
    return {v_mask(slots, t, strict) for t in v_probes(slots)}


def restrict(masks, indices):
    return {sum(((m >> old) & 1) << new for new, old in enumerate(indices)) for m in masks}


def main():
    start = perf_counter()
    check(affine_signs([], 0) == {(0, 0)}, 'empty affine arrangement')
    # x, x, -x, 0, 1, -1: repeated, opposed, constant and zero forms.
    signs = affine_signs([(0, 1), (0, 1), (0, -1), (0, 0), (1, 0), (-1, 0)], 1)
    check(signs == {(19, 36), (20, 35), (16, 32)}, 'affine equality/repeats/constants')
    check(affine_signs([(0,), (2,), (-3,)], 0) == {(2, 4)}, 'zero-dimensional constants')
    check(affine_signs([(1, 0), (0, 1), (0, -1)], 1) ==
          {(3, 4), (5, 2), (1, 0)}, 'strict opposite/equality')
    check(len(affine_signs([(0, 1, 0), (0, 0, 1), (0, 1, 1)], 2)) == 13,
          'three concurrent lines: six chambers, six rays and origin')

    all_u = all_v = all_lift_v = None
    for k in range(1, 7):
        slots = FIXTURE[:k]
        u, gu = lift_u(slots), u_oracle(slots)
        v, gv = lift_v(slots), v_oracle(slots)
        check(u == gu, f'U mismatch k={k}: {u ^ gu}')
        check(gv <= v, f'V missing k={k}: {gv-v}')
        # The production fallback may be larger than either reference lift.
        circles = [Circle(x, 0, r*r) for x, r in slots]
        fallback = set(catalogue(circles))
        check(u <= fallback and v <= fallback, f'fallback missing k={k}')
        print(f'k={k}: U={len(u)} V-geometric={len(gv)} V-lift={len(v)} '
              f'V-extra={len(v-gv)} fallback={len(fallback)}')
        all_u, all_v, all_lift_v = u, gv, v

    # Check every submultiset of slot indices, including empty and both copies
    # of the duplicate, against independently rebuilt event oracles.
    subset_count = 0
    for n in range(7):
        for indices in combinations(range(6), n):
            sub = tuple(FIXTURE[i] for i in indices)
            check(restrict(all_u, indices) == u_oracle(sub), f'U restriction {indices}')
            if sub:
                check(restrict(all_v, indices) == v_oracle(sub), f'V restriction {indices}')
            else:
                check(restrict(all_v, indices) == {0}, 'empty V restriction')
            check(restrict(all_lift_v, indices) == lift_v(sub), f'lifted V restriction {indices}')
            subset_count += 1
    # A wall on the rightmost point is excluded; actual tangencies count,
    # while coincident unit circles do not count as a discrete contact.
    equality_signs = affine_signs([(0, 1), (0, -1)], 1)
    check((0, 0) in equality_signs and (3, 0) not in equality_signs,
           'U wall equality is not strict intersection')
    # Exercise six distinct circles as well as the multiset above.
    distinct = FIXTURE[:4] + ((F(1, 2), F(3, 2)), FIXTURE[-1])
    check(len(set(distinct)) == 6 and lift_u(distinct) == u_oracle(distinct)
          and v_oracle(distinct) <= lift_v(distinct), 'six distinct circles')
    x, radius, a, b = F(0), F(1), F(1), F(2)
    open_hit = a < x+radius and x-radius < b
    closed_hit = a <= x+radius and x-radius <= b
    check(not open_hit and closed_hit, 'closure-only slab contact must be excluded')
    check(v_mask(((F(0), F(1)),), F(2)) == 1, 'external tangent')
    check(v_mask(((F(0), F(2)),), F(1)) == 1, 'internal tangent')
    check(v_mask(((F(0), F(1)),), F(0)) == 0, 'identical query')
    check(v_mask(((F(0), F(1)),), F(2), True) == 0, 'strict tangent control')
    print(f'PASS six distinct circles, six slots with a duplicate, {subset_count} restrictions; '
          f'U-closed-control={len(u_oracle(FIXTURE, True))}; '
          f'V-strict-control={len(v_oracle(FIXTURE, True))}; '
          f'V-strict-different={len(all_v ^ v_oracle(FIXTURE, True))}')
    print(f'example off-curve V mask: {min(all_lift_v - all_v):06b} '
          '(bit i is slot i; mask not realized by any t)')
    print(f'limits: one rational axis-aligned fixture; slabs bounded in x; '
          f'V lift is a superset, not a parabola characterization; '
          f'no complexity or general-geometry claim; {perf_counter()-start:.3f}s')


if __name__ == '__main__':
    main()
