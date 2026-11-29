"""Finite geometric integration audit: python3 audit/check_cutting_merge_reduce.py.

This is an open vertical-slab query family for collinear rational circles, not
an oracle for general cells. Capacities and error bounds below are empirical.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
from time import perf_counter
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_merge_net import compress_overcatalogue, heavy_net, paired_halve


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def probes(endpoints):
    """Represent all endpoint cells and equality positions by exact rationals."""
    endpoints = sorted(set(endpoints))
    return ([endpoints[0]-1] +
            [z for x, y in zip(endpoints, endpoints[1:]) for z in (x, (x+y)/2)] +
            [endpoints[-1], endpoints[-1]+1])


def catalogue(slots):
    # A circle meets open slab (a,b) iff its projection [c-r,c+r] overlaps it.
    q = probes([x for c, r in slots for x in (c-r, c+r)])
    return tuple(sorted({sum(1 << i for i, (c, r) in enumerate(slots)
                             if a < c+r and b > c-r)
                         for a in q for b in q if a < b}))


def oracle(slots, a, b):
    # Independent center-distance formulation, with strict tangent boundaries.
    def meets(c, r):
        if c <= a:
            return r > a-c
        if c >= b:
            return r > c-b
        return True
    return sum(meets(c, r) for c, r in slots)


def contact(x, y):
    if x == y:
        return False
    c, r = x
    d, s = y
    return abs(r-s) <= abs(c-d) <= r+s


def main():
    start = perf_counter()
    # All 55 circles are distinct; rational radii are 1/3, 2/3, 1, 4/3.
    circles = tuple((F((17*i) % 19, 3), F(1+(7*i) % 4, 3)) for i in range(55))
    check(len(set(circles)) == 55, 'circle labels must be distinct')
    padded = circles + circles[:9]
    q = probes([x for c, r in padded for x in (c-r, c+r)])
    calls = []
    def checked_catalogue(slots):
        masks = catalogue(slots)
        # A second formulation checks every global endpoint-order representative
        # against the local catalogue, including padded or selected repetitions.
        mask_set = set(masks)
        for a in q:
            for b in q:
                if a < b:
                    mask = sum(1 << i for i, circle in enumerate(slots)
                               if oracle((circle,), a, b))
                    check(mask in mask_set, 'local catalogue misses true slab')
        calls.append((len(slots), len(masks)))
        return masks

    # Small empirical capacities intentionally bypass astronomical theoretical
    # cutoffs; the existing routine checks admissibility for every halving.
    sample = compress_overcatalogue(padded, checked_catalogue, root_limit=4, capacity=8)
    check(len(sample) == 4 and len(calls) == 8 and
          [n for n, _ in calls].count(16) == 7 and calls[-1][0] == 8,
          'expected multilevel tree and final root halving')

    maxerr = F(0)
    slabs = 0
    for a in q:
        for b in q:
            if a < b:
                err = abs(F(oracle(padded, a, b), len(padded)) -
                          F(oracle(sample, a, b), len(sample)))
                maxerr = max(maxerr, err)
                slabs += 1
    check(maxerr <= F(1, 2), 'whole-input claimed error violated')
    # A stricter false empirical claim must be caught.
    try:
        check(maxerr <= F(7, 16), 'negative-control error claim violated')
    except AssertionError:
        pass
    else:
        raise AssertionError('false error claim was not detected')

    # Existing selection routine: use actual circle-boundary contacts, and test
    # every strictly heavy slab trace on the compressed slots. This selection
    # does not itself promise a frequency approximation for the draw sequence.
    masks = checked_catalogue(sample)
    draws, density = heavy_net(sample, masks, contact, rho=2, t=16)
    heavy = [m for m in masks if 8*m.bit_count() > len(sample)]
    check(all(any(m & (1 << i) for i in draws) for m in heavy), 'heavy trace missed')
    z = sum(contact(sample[draws[i]], sample[draws[j]])
            for i in range(len(draws)) for j in range(i+1, len(draws)))
    check(z < 4*len(draws)**2*density if density else z == 0, 'contact penalty')

    # The existing halving guard must reject an overlarge failure expectation.
    bad_mask = sum(1 << (2*i) for i in range(16))
    try:
        paired_halve(tuple(range(32)), (bad_mask,)*2000)
    except ValueError:
        pass
    else:
        raise AssertionError('unsafe catalogue was not rejected')
    print(f'PASS rational circles=55 radii=1/3,2/3,1,4/3 padding=9 output=4; '
          f'tree_halves=7 root_halves=1 slabs={slabs} max_error={maxerr} bound=1/2')
    print(f'PASS local trace counts={[k for _, k in calls[:-1]]}; '
          f'heavy_traces={len(heavy)} draws={len(draws)} distinct_drawn={len(set(draws))} '
          f'contact_density={density} contacts={z}; '
          f'unsafe-expectation and false-error negative controls rejected; '
          f'runtime={perf_counter()-start:.3f}s')


if __name__ == '__main__':
    main()
