"""Finite exact control of the planar singleton-tip encoding, not a solver.

Run from the project root: python3 -B audit/check_singleton_tip_transfer.py
and python3 -B -O -m audit.check_singleton_tip_transfer. The finite controls
say nothing about asymptotic complexity or the full sphere-chart reduction.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'src'), str(ROOT / 'audit')]
from cutting_column_exact import Circle, member_sign
from stopped_circle_depth import solve
from check_cubic_anchor_reduction import planar


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def rational_score(records, p):
    x, y = p
    result = 0
    for c, inside, outside in records:
        d = (x-c.x)**2 + (y-c.y)**2 - c.r2
        result += inside * (d <= 0) + outside * (d >= 0)
    return result


def witness_score(records, point):
    result = 0
    for c, inside, outside in records:
        sign = member_sign(c, *point)
        result += inside * (sign <= 0) + outside * (sign >= 0)
    return result


def oracle(records):
    return planar([((c.x, c.y), c.r2, outside, weight)
                   for c, i, o in records
                   for outside, weight in ((False, i), (True, o)) if weight])[0]


def check(name, records, tips):
    """Tips are (rational point, nonnegative integer weight) pairs."""
    grouped = Counter()
    for (x, y), weight in tips:
        require(type(weight) is int and weight >= 0, name + ': bad tip weight')
        grouped[(F(x), F(y))] += weight  # Counter retains zero-weight keys.
    regular, regular_point, _ = solve(records, [])
    require(regular == witness_score(records, regular_point) == oracle(records),
            name + ': regular-only score or witness mismatch')
    if not grouped:
        return regular, None

    ordered = sorted(grouped)
    gaps = [u-x if u != x else v-y
            for (x, y), (u, v) in zip(ordered, ordered[1:])]
    delta = min(gaps) if gaps else F(1)
    radius = delta / 8
    w = sum(i+o for _, i, o in records) + sum(grouped.values())
    a = w + 1
    augmented = [(c, 2*i, 2*o) for c, i, o in records]
    gadgets = {}
    for (x, y), g in grouped.items():
        pair = (Circle(x-radius, y, radius**2),
                Circle(x+radius, y, radius**2))
        gadgets[(x, y)] = pair
        augmented.extend((c, 2*a+g, 0) for c in pair)

    scores = {p: rational_score(records, p) + g for p, g in grouped.items()}
    best_tip = max(scores.values())
    value, point, _ = solve(augmented, [])
    require(value == witness_score(augmented, point) == oracle(augmented),
            name + ': augmented score or witness mismatch')
    require(value == 4*a + 2*best_tip,
            f'{name}: transfer mismatch {value} != {4*a + 2*best_tip}')
    matched = [p for p, pair in gadgets.items()
               if all(member_sign(c, *point) <= 0 for c in pair)]
    require(len(matched) == 1 and scores[matched[0]] == best_tip,
            f'{name}: returned winner does not identify a maximizing tip: {matched}')
    # Rescore the *two returned points*, not just the two oracle values.
    def original_score(pt):
        return witness_score(records, pt) + sum(
            grouped[p] for p, pair in gadgets.items()
            if all(member_sign(c, *pt) <= 0 for c in pair))
    require(max(original_score(regular_point), original_score(point)) ==
            max(regular, best_tip), name + ': no returned point attains the original optimum')
    return regular, best_tip


def main():
    c = Circle
    fixtures = [
        ('empty', [], []),
        ('regular-only', [(c(0, 0, 1), 1, 2)], []),
        ('zero-repeated', [], [((0, 0), 0), ((0, 0), 0), ((1, 0), 0)]),
        ('repeated-weight', [], [((0, 0), 2), ((0, 0), 3), ((1, 1), 4)]),
        ('same-x-close', [], [((0, 0), 1), ((0, F(1, 2**16)), 2),
                              ((0, F(1, 2**15)), 0), ((F(1, 2**18), 5), 1)]),
        ('mixed-rim', [(c(0, 0, 1), 2, 3), (c(2, 0, 1), 1, 2)],
         [((1, 0), 0), ((0, 0), 3), ((3, 0), 2)]),
        ('coincident-support', [(c(-F(1, 8), 0, F(1, 64)), 2, 3)],
         [((0, 0), 1)]),
        ('global-negative', [(c(10, 0, 1), 10, 0)], [((0, 0), 1)]),
        ('double-bonus-negative', [(c(0, 0, F(1, 4)), 3, 0)],
         [((0, 0), 1), ((0, 0), 0), ((2, 0), 3)]),
    ]
    for name, records, tips in fixtures:
        regular, best_tip = check(name, records, tips)
        if name == 'global-negative':
            require(best_tip == 1 and regular == 10 and regular > best_tip,
                    'negative fixture must demonstrate the need for regular-only call')
        if name == 'double-bonus-negative':
            # Paying the entire singleton weight on *both* artificial disks
            # reverses the order of these tips: true scores 4,3 become 5,6.
            require(best_tip == 4 and
                    rational_score(records, (0, 0))+2*1 < rational_score(records, (2, 0))+2*3,
                    'negative fixture must expose double-counting the singleton bonus')

    rng = random.Random(0x51A61E)
    generated = 24
    for case in range(generated):
        records = [(c(F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 2),
                      F(rng.choice((1, 2, 4)), 4)), rng.randrange(4), rng.randrange(4))
                   for _ in range(rng.randrange(4))]
        tips = [((F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 2)),
                 rng.randrange(4)) for _ in range(rng.randrange(5))]
        if tips and case % 3 == 0:
            tips.append((tips[0][0], rng.randrange(4)))
        check(f'generated-{case}', records, tips)
    print(f'PASS: {len(fixtures)} fixtures + {generated} generated cases; '
          'regular-only and augmented exact witnesses and independent planar maxima checked')


if __name__ == '__main__':
    main()
