"""Compare the floating prototype against an independent exact rational oracle.

The oracle enumerates support sets of size <= D+1 for a minimum enclosing ball.
Its Fraction calculations and closed-ball membership tests are exact. This is
deliberately slower than the algorithm being checked. No external dependencies.
"""

from fractions import Fraction
from itertools import combinations
import random

from solver import cap_maximum, maximum_unit_ball


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve_linear(matrix, rhs):
    n = len(rhs)
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def oracle(points):
    points = [tuple(Fraction(x) for x in p) for p in points]
    d = len(points[0])
    best = 0
    for size in range(1, min(d + 1, len(points)) + 1):
        for support in combinations(points, size):
            p = support[0]
            vectors = [tuple(x - y for x, y in zip(q, p)) for q in support[1:]]
            coefficients = solve_linear(
                [[dot(a, b) for b in vectors] for a in vectors],
                [dot(a, a) / 2 for a in vectors],
            )
            if coefficients is None:
                continue
            center = tuple(p[j] + sum(t * v[j] for t, v in zip(coefficients, vectors))
                           for j in range(d))
            if sum((x - y) ** 2 for x, y in zip(center, p)) > 1:
                continue
            count = sum(sum((x - y) ** 2 for x, y in zip(center, q)) <= 1
                        for q in points)
            best = max(best, count)
    return best


def check(points):
    expected = oracle(points)
    actual, center = maximum_unit_ball(points)
    witness_count = sum(sum((x - y) ** 2 for x, y in zip(center, p)) <= 1 + 1e-7
                        for p in points)
    assert actual == expected, (points, expected, actual, center)
    assert witness_count == actual, (points, actual, witness_count, center)


def main():
    cases = 0
    rng = random.Random(20261012)
    for d in range(1, 6):
        zero = (0,) * d
        e = (1,) + (0,) * (d - 1)
        minus_e = (-1,) + (0,) * (d - 1)
        named = [
            [zero],
            [zero] * 5,
            [e, minus_e],  # Tangency: the only center covering both is zero.
            [e, minus_e, zero, zero],
            [(3 * i,) + (0,) * (d - 1) for i in range(5)],
            [(Fraction(i, 2),) + (0,) * (d - 1) for i in range(-3, 4)],
        ]
        for points in named:
            check(points)
            cases += 1
        for _ in range(50):
            n = rng.randint(1, 8)
            points = [tuple(Fraction(rng.randint(-4, 4), 2) for _ in range(d))
                      for _ in range(n)]
            check(points)
            cases += 1

    # Every nonempty subset of a degenerate planar configuration, and its
    # embedding in 3-space. Includes duplicates and multiple equal-angle events.
    pool = [(0, 0), (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
    for mask in range(1, 1 << len(pool)):
        points = [p for i, p in enumerate(pool) if mask & (1 << i)]
        check(points)
        check([p + (0,) for p in points])
        cases += 2

    # Exercise general caps, especially large caps and whole-sphere constants,
    # rather than just the initially small caps induced by congruent balls.
    cap_cases = [
        ([], 0),
        ([((0, 0), 0)], 1),
        ([((1, 0), -1), ((0, 0), 1)], 1),
        ([((1, 0), 1), ((1, 0), 1), ((-1, 0), 1)], 2),
        ([((1, 0), 0), ((-1, 0), 0)], 2),
        ([((1, 0), -Fraction(1, 2)), ((-1, 0), -Fraction(1, 2))], 2),
    ]
    for caps, expected in cap_cases:
        actual, _ = cap_maximum(caps, 2)
        assert actual == expected, (caps, expected, actual)
    print(f"PASS: {cases} point sets agree with exact rational support-set oracle")
    print(f"PASS: {len(cap_cases)} direct circle-cap edge cases")
    print("Dimensions 1-5; fixed seed 20261012; returned centers also checked")
    print("This validates test instances, not floating-point exactness in general.")


if __name__ == "__main__":
    main()
