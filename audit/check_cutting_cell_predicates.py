"""Independent column-event audit of U, plus focused exact contact cases for V."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_cell_predicates import circle_meets_open_cell, circles_contact_in_open_cell
from cutting_column_exact import Circle, X, between, contacts, extrema, height
from stopped_circle_depth import Cell, Graph


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def oracle(cell, c):
    # Breakpoints include intersections with *both* horizontal and curved
    # clipping sides, as well as circle extrema. Probe every open interval
    # and every interior event column; no optimization is shared with U.
    events = list(extrema(c))
    for side in (cell.low, cell.high):
        if side.circle is not None:
            events.extend(contacts(c, side.circle))
        else:
            rad = c.r2 - (side.horizontal - c.y)**2
            if rad >= 0:
                events.extend((X(c.x, -1, rad), X(c.x, 1, rad)))
    xs = sorted([cell.start, cell.end] +
                [x for x in events if cell.start < x < cell.end])
    unique = []
    for x in xs:
        if not unique or x != unique[-1]:
            unique.append(x)
    box = max(abs(cell.start.h) + abs(cell.start.v)*(cell.start.q+1),
              abs(cell.end.h) + abs(cell.end.v)*(cell.end.q+1), F(10)) + 1
    probes = unique[1:-1] + [X(between(a, b, box)) for a, b in zip(unique, unique[1:])]
    for x in probes:
        lo, hi = cell.low.at(x), cell.high.at(x)
        for sign in (-1, 1):
            y = height(c, sign, x)
            if y is not None and lo < y < hi:
                return True
    return False


def line(y):
    return Graph(None, 0, F(y))


def cell(a, b, lo, hi):
    return Cell(X(a), X(b), lo, hi)


def main():
    support = Circle(0, 0, 4)
    upper, lower = Graph(support, 1), Graph(support, -1)
    opposite = Graph(Circle(0, 2, 4), -1)
    cells = [cell(-2, 2, lower, upper),  # collapsed walls
             cell(-1, 1, line(-3), upper),
             cell(-1, 1, lower, line(3)),
             cell(-2, 2, line(-2), line(2)),
             cell(0, 1, line(0), line(1)),
             Cell(X(0, 1, 3), X(2), upper, opposite),  # pinches at sqrt(3)
             Cell(X(-2), X(0, -1, 3), upper, opposite)]
    circles = [Circle(x, y, r) for x, y, r in product(range(-3, 4), range(-3, 4),
                                                       (F(1, 16), F(1), F(4), F(9)))]
    # Exact near tangencies and curved-side internal/external tangencies.
    circles += [Circle(F(3, 2) + delta, 0, F(1, 4))
                for delta in (-F(1, 10000), F(0), F(1, 10000))]
    circles += [Circle(F(5, 2) + delta, 0, F(1, 4))
                for delta in (-F(1, 10000), F(0), F(1, 10000))]
    count = 0
    for domain, c in product(cells, circles):
        actual, expected = circle_meets_open_cell(domain, c), oracle(domain, c)
        check(actual == expected, f'U mismatch: {domain}, {c}: {actual} != {expected}')
        count += 1

    check(not circle_meets_open_cell(cells[0], Circle(F(5, 2), 0, F(1, 4))),
          "curved-side closure-only tangency must be excluded")
    check(circle_meets_open_cell(cells[0], Circle(0, 0, F(1, 4))),
          "contained circle must be included")
    box = cell(-2, 2, line(-2), line(2))
    cases = [
        (box, Circle(0, 0, 1), Circle(0, 0, 1), False),
        (box, Circle(0, 0, 1), Circle(0, 0, 4), False),
        (box, Circle(0, 0, 1), Circle(2, 0, 1), True),
        (box, Circle(0, 0, 1), Circle(0, 2, 1), True),
        (cell(-2, 1, line(-2), line(2)), Circle(0, 0, 1), Circle(2, 0, 1), False),
        (cell(-2, 2, line(-2), line(1)), Circle(0, 0, 1), Circle(0, 2, 1), False),
        (cell(-2, 2, line(0), line(2)), Circle(0, 0, 1), Circle(1, 0, 1), True),
        (cell(-2, 2, line(-F(1, 2)), line(F(1, 2))), Circle(0, 0, 1), Circle(1, 0, 1), False),
        (box, Circle(0, 0, 1), Circle(2 + F(1, 10000), 0, 1), False),
        (box, Circle(0, 0, 1), Circle(2 - F(1, 10000), 0, 1), True),
        (cells[0], Circle(0, 1, 1), Circle(0, 3, 1), False),  # on curved cap only
        (cells[0], Circle(-1, 1, 2), Circle(1, 1, 2), True),  # one hit in, one out
        (cell(-1, 1, line(0), upper), Circle(-1, 1, 2), Circle(1, 1, 2), False),
        (cells[5], Circle(F(9, 10), 1, 1), Circle(F(29, 10), 1, 1), True),
    ]
    for domain, c, d, expected in cases:
        for a, b in ((c, d), (d, c)):
            check(circles_contact_in_open_cell(domain, a, b) == expected,
                  f'V mismatch: {domain}, {a}, {b}, expected {expected}')
    print(f'PASS: U agrees with independent column oracle on {count} cases')
    print(f'PASS: V on {len(cases)} focused cases in both argument orders')


if __name__ == '__main__':
    main()
