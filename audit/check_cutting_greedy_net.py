"""Finite independent enumeration controls, not a proof or range oracle.

Run: python3 audit/check_cutting_greedy_net.py
     python3 -O audit/check_cutting_greedy_net.py
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_greedy_net import GreedyNet, PreconditionError
from check_cubic_cutting_pairs import circle, rect, kernel, density


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def relation(slots, edge):
    return {(x, y): bool(edge(x, y)) for x in set(slots) for y in set(slots)}


def terminal(indices, masks, rel, slots, t, d):
    missed = sum(not any(mask[i] for i in indices) for mask in masks)
    z = sum(rel[slots[indices[i]], slots[indices[j]]]
            for i in range(t) for j in range(i + 1, t))
    return F(missed) + (F(z, 1) / (4 * t * t * d) if d else 0)


def exercise(slots, masks, rel, t, accepted=True):
    net = GreedyNet(slots, masks, rel, t)
    a = len(slots)
    d = F(sum(rel[x, y] for x in slots for y in slots), 2 * a * a)
    check(net.d == d, 'independent density')
    for k in range(t + 1):
        for prefix in product(range(a), repeat=k):
            completions = list(product(range(a), repeat=t-k))
            expected = sum((terminal(prefix + tail, masks, rel, slots, t, d)
                            for tail in completions), F(0)) / len(completions)
            check(net.potential(prefix) == expected, 'conditional identity')
            if k < t:
                check(net.potential(prefix) == sum((net.potential(prefix + (i,))
                      for i in range(a)), F(0)) / a, 'conditional averaging')
    check((net.potential(()) < 1) == accepted, 'precondition fixture')
    if not accepted:
        try:
            net.select()
        except PreconditionError:
            return net
        raise AssertionError('must reject')
    chosen = net.select()
    check(len(chosen) == t and all(any(m[i] for i in chosen) for m in masks), 'hits')
    z = sum(rel[slots[chosen[i]], slots[chosen[j]]]
            for i in range(t) for j in range(i+1, t))
    check(z < 4*t*t*d if d else z == 0, 'pair bound')
    prefix = ()
    for i in chosen:
        options = [net.potential(prefix + (j,)) for j in range(a)]
        check(i == options.index(min(options)), 'first-index deterministic tie')
        check(options[i] <= net.potential(prefix), 'nonincreasing potential')
        prefix += (i,)
    return net


def main():
    slots = ('a', 'a', 'b', 'c')
    rel = relation(slots, lambda x, y: x != y)
    masks = [(True, True, True, False), (True, True, False, True)]
    exercise(slots, masks, rel, 3)
    zero = relation(slots, lambda x, y: False)
    check(exercise(slots, [(True, True, True, True)], zero, 2).select() == (0, 0), 'zero ties and repeats')
    exercise(slots, [tuple(False for _ in slots)], zero, 2, False)
    exercise(slots, [], zero, 1)
    exercise(slots, [(True, False, False, False)], zero, 1)
    exercise(slots, [(False, False, False, False)], zero, 1, False)
    # Exactly one, not merely greater than one, is rejected.
    exercise(slots, [(True, True, True, False)] * 4, zero, 1, False)
    a, b = circle(0, 0, 1), circle(1, 0, 1)
    box = rect(0, 2, -2, 1)
    geom = (a, a, b)
    g = relation(geom, lambda x, y: kernel(x, y, box))
    net = exercise(geom, [(True, True, False), (False, False, True)], g, 3)
    check(net.d == density(geom, box) and net.d > 0, 'geometric open rectangle density')
    for bad in ({(x, y): False for x in set(slots) for y in set(slots) if x != y},
                {(x, y): x == y for x in set(slots) for y in set(slots)},
                {(x, y): (x, y) == ('a', 'b') for x in set(slots) for y in set(slots)}):
        try:
            GreedyNet(slots, [], bad, 1)
        except ValueError:
            continue
        raise AssertionError('invalid relation accepted')
    for args in [((), [], {}, 1), (slots, [], zero, 0), (slots, [(True,)], zero, 1),
                 (slots, [], zero, True)]:
        try:
            GreedyNet(*args)
        except ValueError:
            continue
        raise AssertionError('invalid input accepted')
    print('PASS exact conditional enumeration, averaging, greedy bounds and rectangle fixture')
    print('Finite supplied catalogue only; no arbitrary range oracle or asymptotic claim.')


if __name__ == '__main__':
    main()
