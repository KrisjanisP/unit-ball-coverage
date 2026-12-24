"""Finite exact demonstrations of the two proposed hierarchy budget checks.

This is not the general sampler or a fallback. Each refinement proposes the
first t parent conflicts; a rejected pass stops there. _subdivide materializes
bounded fan-out from that bounded sample; child lists are checked one at a time.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_cell_predicates import circle_meets_open_cell
from cutting_column_exact import Circle, X
from stopped_circle_depth import Cell, Graph, _subdivide


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def audit(circles, rho, A, t):
    """Return (failure or None, level counts, splits, carries, J)."""
    if any(type(x) is not int for x in (rho, A, t)):
        raise ValueError('rho, A and t must be integers')
    if rho < 2 or A < 1 or t < 1 or not circles or len(set(circles)) != len(circles):
        raise ValueError('expected distinct nonempty circles, rho >= 2, A,t >= 1')
    m = len(circles)
    J, power = 0, 1
    while power * rho <= m:
        J, power = J + 1, power * rho
    box = max(abs(c.x) + abs(c.y) + c.r2 + 3 for c in circles)
    root = Cell(X(-box), X(box), Graph(None, 0, -box), Graph(None, 0, box))
    counts = [0] * (J + 1)
    counts[0] = 1
    splits = [0] * (J + 1)
    carries = [0] * (J + 1)
    stats = Counter()

    def visit(cell, conflicts, depth):
        if depth == J:
            return None
        j = depth + 1
        if len(conflicts) * rho**j <= m:
            children = ((cell, conflicts, True),)
        else:
            splits[j] += 1
            cells, _, _, _ = _subdivide(cell, conflicts[:t], box, stats)
            children = ((child, None, False) for child in cells)
        for child, known, carried in children:
            counts[j] += 1
            if counts[j] > A * rho**(2*j):
                return ('cells', j, counts[j], A * rho**(2*j))
            if carried:
                carries[j] += 1
                child_conflicts = known
            else:
                found = []
                for c in conflicts:
                    if circle_meets_open_cell(child, c):
                        found.append(c)
                        if len(found) * rho**j > m:
                            return ('conflicts', j, len(found), m // rho**j)
                child_conflicts = tuple(found)
            if len(child_conflicts) * rho**j > m:
                return ('conflicts', j, len(child_conflicts), m // rho**j)
            failure = visit(child, child_conflicts, j)
            if failure:
                return failure
        return None

    failure = visit(root, tuple(circles), 0)
    return failure, counts, splits, carries, J


def main():
    family = tuple(Circle(4*i, 0, 1) for i in range(4))
    box = max(abs(c.x) + abs(c.y) + c.r2 + 3 for c in family)
    root = Cell(X(-box), X(box), Graph(None, 0, -box), Graph(None, 0, box))
    children, _, _, _ = _subdivide(root, family[:2], box, Counter())
    check(any(c.low.circle is not None or c.high.circle is not None
              for c in children), 'expected curved stopped cells')
    accepted = audit(family, rho=2, A=10, t=2)
    conflicts = audit(tuple(Circle(0, 0, r) for r in (16, 9, 4, 1)),
                      rho=2, A=100, t=1)
    cells = audit(family, rho=2, A=1, t=1)
    check(accepted[0] is None and accepted[4] >= 2, 'accepted hierarchy failed')
    check(accepted[2][1] and accepted[2][2], 'expected two refinement levels')
    check(accepted[1] == [1, 9, 17] and accepted[3][2] == 8,
          'unexpected accepted level or carry counts')
    check(conflicts[0] == ('conflicts', 1, 3, 2), 'expected conflict-list rejection')
    check(cells[0] == ('cells', 1, 5, 4), 'expected level-count rejection')
    print(f'PASS: accepted {accepted[1]} cells by level, {accepted[3][2]} final carries')
    for result in (conflicts[0], cells[0]):
        kind, depth, observed, limit = result
        print(f'PASS: rejected level {depth}: {kind} {observed} exceeds budget {limit}')


if __name__ == '__main__':
    main()
