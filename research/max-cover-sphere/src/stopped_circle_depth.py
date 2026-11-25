"""Reference consumer of supplied splits for closed, rational signed disks.

Coordinates/radii squared are rational; the disks need not be congruent or
coaxial. We compute stopped walls and curved children, not a grid of columns.
The split schedule is supplied, and rational separation is used for probes.
This is an exact reference, not the complexity-certified sample constructor.
"""
from cutting_cell_predicates import circle_meets_open_cell

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, groupby

from cutting_column_exact import (X, between, constant_y, contacts, extrema,
                                  height, member_sign)


@dataclass(frozen=True)
class Graph:
    """One circle branch, or a horizontal side when circle is None."""
    circle: object
    sign: int
    horizontal: F = F(0)

    def at(self, x):
        if self.circle is None:
            return constant_y(x, self.horizontal)
        return height(self.circle, self.sign, x)


@dataclass
class Cell:
    start: X
    end: X
    low: Graph
    high: Graph


def _distinct(values):
    return [key for key, _ in groupby(sorted(values))]


def _branches(cs):
    return [Graph(c, sign) for c in cs for sign in (-1, 1)]


def _columns(cell, cs):
    """Include extra candidate columns; only local marked heights launch walls."""
    xs = []
    for c in cs:
        xs.extend(extrema(c))
        for bound in (cell.low.circle, cell.high.circle):
            if bound is not None and c != bound:
                xs.extend(contacts(c, bound))
    for c, d in combinations(cs, 2):
        xs.extend(contacts(c, d))
    # Horizontal sides occur only on the root rectangle's two outer lines.
    return [cell.start, *_distinct(x for x in xs if cell.start < x < cell.end), cell.end]


def _groups(cell, graphs, x):
    """Ordered equal-height groups in the closed vertical fibre at x."""
    low, high = cell.low.at(x), cell.high.at(x)
    if low is None or high is None or not low < high:
        raise ArithmeticError("cell bounds must exist and be ordered at an interior column")
    entries = [(low, cell.low), (high, cell.high)]
    for g in graphs:
        if g == cell.low or g == cell.high:
            continue  # a coincident parent side is not an internal graph
        y = g.at(x)
        if y is not None and not y < low and not high < y:
            entries.append((y, g))
    entries.sort(key=lambda v: v[0])
    return [(y, tuple(g for _, g in grp))
            for y, grp in groupby(entries, key=lambda v: v[0])]


def _bands(cell, graphs, left, right, box):
    x = X(between(left, right, box))
    groups = _groups(cell, graphs, x)
    if any(len(gs) != 1 for _, gs in groups):
        raise ArithmeticError("interior sample column was critical")
    bounds = [gs[0] for _, gs in groups]
    return list(zip(bounds[:-1], bounds[1:])), bounds[1:-1]


def _subdivide(cell, selected, box, stats):
    """Return glued children, open circle pieces, stopped segments, and vertices."""
    graphs = _branches(selected)
    xs = _columns(cell, selected)
    arcs, walls, vertices, children = [], [], [], []
    live = {}
    for j, (left, right) in enumerate(zip(xs, xs[1:])):
        bands, interiors = _bands(cell, graphs, left, right, box)
        arcs.extend((g, left, right) for g in interiors)
        keep = set()
        if j:
            groups = _groups(cell, graphs, left)
            marked = [len(gs) > 1 for _, gs in groups]
            # Groups contain distinct branches: two at an extremum, several
            # at a common contact, or one arriving at a parent side.
            vertices.extend((left, y) for y, _ in groups[1:-1])
            for k, ((y0, gs0), (y1, gs1)) in enumerate(zip(groups, groups[1:])):
                if marked[k] or marked[k+1]:
                    walls.append((left, y0, y1))
                    if ((k == 0 and marked[k] and cell.low.circle is not None)
                            or (k+1 == len(groups)-1 and marked[k+1] and cell.high.circle is not None)):
                        stats['curved_inward_walls'] += 1
                else:
                    pair = (gs0[0], gs1[0])
                    if pair not in live or pair not in bands:
                        raise ArithmeticError("unblocked column changed a bounding branch")
                    keep.add(pair)
            stats['unblocked_joins'] += len(keep)
        for (lo, hi), start in live.items():
            if (lo, hi) not in keep:
                children.append(Cell(start, left, lo, hi))
        live = {key: live[key] if key in keep else left for key in bands}
    for (lo, hi), start in live.items():
        children.append(Cell(start, cell.end, lo, hi))
    stats['stopped_segments'] += len(walls)
    return children, arcs, walls, vertices


def solve(records, selections, *, trace=False):
    """Return (depth, (x,y), counters) for (Circle, inside, outside) records.

    ``selections`` lists one iterable of Circle supports per level; only
    its members in the current parent's open conflict list are selected.
    Both signed weights count on equality. ``trace`` verifies every tested
    candidate against the entire input without using it to choose the winner.
    """
    weights = {}
    for c, inside, outside in records:
        if not all(type(w) is int and w >= 0 for w in (inside, outside)):
            raise ValueError("expected nonnegative integer weights")
        i, o = weights.get(c, (0, 0))
        weights[c] = i + inside, o + outside
    levels = [tuple(dict.fromkeys(s)) for s in selections]
    if any(c not in weights for row in levels for c in row):
        raise ValueError("unknown circle in split schedule")
    all_cs = tuple(weights)
    box = max((abs(c.x)+abs(c.y)+c.r2+3 for c in all_cs), default=F(3))
    root = Cell(X(-box), X(box), Graph(None, 0, -box), Graph(None, 0, box))
    stats = Counter()
    best_point = X(box), constant_y(X(box), 0)
    best = sum(o for i, o in weights.values())

    def contribution(c, pt):
        s = member_sign(c, *pt)
        i, o = weights[c]
        return i*(s <= 0) + o*(s >= 0)

    def score(cs, pt):
        return sum(contribution(c, pt) for c in cs)

    def report(value, pt):
        nonlocal best, best_point
        if trace and value != score(all_cs, pt):
            raise ArithmeticError("offset or closed-event score disagrees with full membership")
        if value > best:
            best, best_point = value, pt

    def sweep(cs, offset, lo, hi, events, at, mid):
        events.sort(key=lambda v: v[0])
        groups = [(t, tuple(c for _, c in g)) for t, g in groupby(events, key=lambda v: v[0])]
        before = mid(lo, groups[0][0] if groups else hi)
        current = offset + score(cs, before)
        report(current, before)
        for j, (t, group) in enumerate(groups):
            at_t = at(t)
            after = mid(t, groups[j+1][0] if j+1 < len(groups) else hi)
            old = score(group, before)
            report(current + score(group, at_t) - old, at_t)
            current += score(group, after) - old
            report(current, after)
            before = after
        stats['swept_groups'] += len(groups)

    def score_arc(cs, offset, g, lo, hi):
        at = lambda x: (x, g.at(x))
        events = []
        for c in cs:
            if c != g.circle:
                events.extend((x, c) for x in _distinct(contacts(c, g.circle))
                              if lo < x < hi and member_sign(c, *at(x)) == 0)
        sweep(cs, offset, lo, hi, events, at, lambda l, r: at(X(between(l, r, box))))

    def score_wall(cs, offset, x, lo, hi):
        events = []
        for c in cs:
            ys = (height(c, s, x) for s in (-1, 1))
            events.extend((y, c) for y in _distinct(y for y in ys if y is not None and lo < y < hi))
        sweep(cs, offset, lo, hi, events, lambda y: (x, y),
              lambda l, r: (x, constant_y(x, between(l, r, box))))

    def leaf(cell, cs, offset):
        columns = _columns(cell, cs)
        probes = [*columns[1:-1], *(X(between(l, r, box)) for l, r in zip(columns, columns[1:]))]
        graphs = _branches(cs)
        for x in probes:
            groups = _groups(cell, graphs, x)
            for y, _ in groups[1:-1]:
                report(offset + score(cs, (x, y)), (x, y))
            for (l, _), (r, _) in zip(groups, groups[1:]):
                y = constant_y(x, between(l, r, box))
                report(offset + score(cs, (x, y)), (x, y))

    todo = [(0, root, all_cs, 0)]
    while todo:
        j, cell, cs, offset = todo.pop()
        stats['nodes'] += 1
        if not cs or j == len(levels):
            leaf(cell, cs, offset)
            continue
        selected = [c for c in levels[j] if c in cs]
        if not selected:
            todo.append((j+1, cell, cs, offset))
            continue
        stats['splits'] += 1
        stats['deepest_split'] = max(stats['deepest_split'], j+1)
        children, arcs, walls, vertices = _subdivide(cell, selected, box, stats)
        for pt in vertices:
            report(offset + score(cs, pt), pt)
        for wall in walls:
            score_wall(cs, offset, *wall)
        for arc in arcs:
            score_arc(cs, offset, *arc)
        for child in children:
            x = X(between(child.start, child.end, box))
            pt = (x, constant_y(x, between(child.low.at(x), child.high.at(x), box)))
            remaining, carry = [], offset
            for c in cs:
                if circle_meets_open_cell(child, c):
                    remaining.append(c)
                else:
                    carry += contribution(c, pt)
            todo.append((j+1, child, tuple(remaining), carry))
    return best, best_point, stats
