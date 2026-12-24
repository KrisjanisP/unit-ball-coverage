"""Exact stopped-cut traversal for closed, rational signed disks.

Coordinates/radii squared are rational; the disks need not be congruent or
coaxial. We compute stopped walls and curved children, not a grid of columns.
Splits may be supplied by level or chosen per parent. Slab ordering, constant
child contributions and edge updates use signs, without separating close
roots by a floating tolerance or by rational bisection.
"""
from cutting_cell_predicates import circle_cell_side

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations, groupby

from cutting_column_exact import (X, constant_y, contacts, extrema,
                                  height, member_sign)
from whole_rim_depth import _rim_germ, _transverse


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


def _leaf_candidates(cell, cs):
    """Native exact marks strictly inside the original open leaf."""
    def inside(x, y):
        return (cell.start < x < cell.end
                and cell.low.at(x) < y < cell.high.at(x))

    x = X(0)
    y = constant_y(x, 0)
    if inside(x, y):
        yield x, y
    for c in cs:
        x = extrema(c)[1]
        y = constant_y(x, c.y)
        if inside(x, y):
            yield x, y
    for c, d in combinations(cs, 2):
        for x in _distinct(contacts(c, d)):
            for y in _distinct(y for y in (height(c, s, x) for s in (-1, 1))
                               if y is not None):
                if inside(x, y) and member_sign(d, x, y) == 0:
                    yield x, y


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
    """Order branches on an event-free open slab without rational separation."""
    del box  # Retained for callers of the former rational-probe implementation.
    entries = []
    for g in dict.fromkeys([cell.low, cell.high, *graphs]):
        a, b = g.at(left), g.at(right)
        if a is not None and b is not None:
            entries.append((g, a, b))

    def compare(u, v):
        for a, b in ((u[1], v[1]), (u[2], v[2])):
            if a < b:
                return -1
            if b < a:
                return 1
        c, d = u[0].circle, v[0].circle
        if c is None:
            c, d = d, c
        if c is None:
            raise ArithmeticError("distinct horizontal graphs coincide")
        if d is None or c == d:
            mid = c.x
        else:
            dx, dy = d.x - c.x, d.y - c.y
            dist2 = dx*dx + dy*dy
            if not dist2:
                raise ArithmeticError("concentric circles cannot have two contacts")
            mid = c.x + (dist2 + c.r2 - d.r2)*dx/(2*dist2)
        x = X(mid)
        a, b = u[0].at(x), v[0].at(x)
        if a is None or b is None or not left < x < right or a == b:
            raise ArithmeticError("could not resolve two endpoint contacts")
        return -1 if a < b else 1

    ordered = [e[0] for e in sorted(entries, key=cmp_to_key(compare))]
    i, j = ordered.index(cell.low), ordered.index(cell.high)
    if i >= j:
        raise ArithmeticError("cell bounds must be ordered on the open slab")
    bounds = ordered[i:j+1]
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


def solve(records, selections=None, *, trace=False, leaf_size=4, selector=None,
          rho=None, cell_budget=1, fallback_selector=None, fallback_rho=None):
    """Return (depth, (x,y), counters) for (Circle, inside, outside) records.

    ``selections`` lists one iterable of Circle supports per level; only
    its members in the current parent's open conflict list are selected. When
    omitted, split parents larger than ``leaf_size``. A custom
    ``selector(cell, cs, box)`` supplies one sample for each such parent;
    it must contain only parent conflicts and produce a strictly shrinking
    split. Otherwise up to three deterministic singleton nominations are
    scored by their actual largest child conflict list.
    With integer ``rho >= 2``, use destination bounds m/rho**j instead
    of leaf_size. ``cell_budget`` is the positive integer A in the trial
    limit A*rho**(2*j). ``selector`` supplies the cheap trial sample; on
    a failed list or capacity check restart at the root with
    ``fallback_selector``. Without a fallback, trial failure raises
    RuntimeError. A fallback sample must satisfy the destination bound.
    ``fallback_rho`` may give the restarted tree its own fixed shrink factor.
    Explicit schedules and rho are mutually exclusive.
    Both side weights count on equality. ``trace`` verifies every tested
    candidate against the entire input without using it to choose the winner.
    """
    if type(leaf_size) is not int or leaf_size < 1:
        raise ValueError("leaf_size must be a positive integer")
    if selections is not None and selector is not None:
        raise ValueError("selector and explicit selections are mutually exclusive")
    if rho is not None and (type(rho) is not int or rho < 2):
        raise ValueError("rho must be an integer >= 2")
    if type(cell_budget) is not int or cell_budget < 1:
        raise ValueError("cell_budget must be a positive integer")
    if rho is not None and selections is not None:
        raise ValueError("rho and explicit selections are mutually exclusive")
    if rho is None and fallback_selector is not None:
        raise ValueError("fallback_selector requires rho")
    if fallback_rho is not None and (fallback_selector is None or type(fallback_rho) is not int or fallback_rho < 2):
        raise ValueError("fallback_rho requires a fallback and an integer >= 2")
    weights = {}
    for c, inside, outside in records:
        if not all(type(w) is int and w >= 0 for w in (inside, outside)):
            raise ValueError("expected nonnegative integer weights")
        i, o = weights.get(c, (0, 0))
        weights[c] = i + inside, o + outside
    levels = None if selections is None else [tuple(dict.fromkeys(s)) for s in selections]
    if levels is not None and any(c not in weights for row in levels for c in row):
        raise ValueError("unknown circle in split schedule")
    all_cs = tuple(weights)
    if not all_cs:
        x = X(0)
        return 0, (x, constant_y(x, 0)), Counter()
    box = max(abs(c.x)+abs(c.y)+c.r2+3 for c in all_cs)
    root = Cell(X(-box), X(box), Graph(None, 0, -box), Graph(None, 0, box))
    stats = Counter()
    best_point = X(box), constant_y(X(box), box)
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

    def sweep(cs, offset, events, at, germ, transverse):
        if not events:
            return  # Both endpoints dominate the sole open gap.
        events.sort(key=lambda v: v[0])
        groups = [(t, tuple(c for _, c in g)) for t, g in groupby(events, key=lambda v: v[0])]
        sides = {c: germ(c) for c in cs}
        current = offset + sum(
            sum(weights[c]) if not sides[c] else
            weights[c][0 if sides[c] < 0 else 1] for c in cs)
        # Every open gap is dominated by a closed contact or an endpoint.
        # Endpoints belong to an earlier boundary or the root.
        for t, group in groups:
            at_t = at(t)
            closed = current + sum(weights[c][1 if sides[c] < 0 else 0]
                                   for c in group)
            report(closed, at_t)
            for c in group:
                if transverse(c, at_t):
                    i, o = weights[c]
                    current += o - i if sides[c] < 0 else i - o
                    sides[c] = -sides[c]
        stats['swept_groups'] += len(groups)

    def score_arc(cs, offset, g, lo, hi):
        at = lambda x: (x, g.at(x))
        events = []
        for c in cs:
            if c != g.circle:
                events.extend((x, c) for x in _distinct(contacts(c, g.circle))
                              if lo < x < hi and member_sign(c, *at(x)) == 0)
        start_y = g.at(lo)
        sweep(cs, offset, events, at,
              lambda c: 0 if c == g.circle else _rim_germ(g.circle, c, g.sign, lo, start_y),
              lambda c, pt: _transverse(g.circle, c, *pt))

    def score_wall(cs, offset, x, lo, hi):
        events = []
        for c in cs:
            ys = (height(c, s, x) for s in (-1, 1))
            events.extend((y, c) for y in _distinct(y for y in ys if y is not None and lo < y < hi))
        def germ(c):
            s = member_sign(c, x, lo)
            return s if s else (-1 if lo < c.y else 1)

        sweep(cs, offset, events, lambda y: (x, y), germ,
              lambda c, pt: pt[1] != c.y)

    def leaf(cell, cs, offset):
        for pt in _leaf_candidates(cell, cs):
            report(offset + score(cs, pt), pt)

    powers = [1]
    if rho is not None:
        while powers[-1] * rho <= len(all_cs):
            powers.append(powers[-1] * rho)
    admitted = Counter({0: 1})
    discarded = Counter()
    fallback = False
    todo = [(0, root, all_cs, 0)]

    def restart(cause, level, batch_size, max_conflicts):
        nonlocal stats, best, best_point, todo, admitted, fallback, rho, powers
        if fallback:
            raise ValueError("fallback split violates destination conflict bound")
        if fallback_selector is None:
            raise RuntimeError(f"trial rejected at level {level}: {cause}; no fallback_selector")
        discarded.update({'trial_' + key: value for key, value in stats.items()})
        discarded.update({f'trial_admitted_level_{j}': count
                          for j, count in admitted.items()})
        discarded['restarts'] += 1
        discarded['rejected_' + cause] += 1
        discarded['rejected_level'] = level
        discarded['rejected_batch_cells'] = batch_size
        discarded['rejected_max_conflicts'] = max_conflicts
        stats = Counter()
        best_point = X(box), constant_y(X(box), box)
        best = sum(o for i, o in weights.values())
        todo = [(0, root, all_cs, 0)]
        admitted = Counter({0: 1})
        if fallback_rho is not None:
            rho, powers = fallback_rho, [1]
            while powers[-1] * rho <= len(all_cs):
                powers.append(powers[-1] * rho)
            if len(powers) == 1:
                stats['fallback_root_leaves'] += 1
        fallback = True

    while todo:
        j, cell, cs, offset = todo.pop()
        stats['nodes'] += 1
        if not cs or (levels is not None and j == len(levels)) or (
                rho is None and levels is None and len(cs) <= leaf_size) or (
                rho is not None and j == len(powers)-1):
            leaf(cell, cs, offset)
            continue
        if rho is not None and len(cs) * powers[j+1] <= len(all_cs):
            if not fallback and admitted[j+1] + 1 > cell_budget * powers[j+1]**2:
                restart('capacity', j+1, 1, len(cs))
                continue
            admitted[j+1] += 1
            stats['carries'] += 1
            todo.append((j+1, cell, cs, offset))
            continue
        if levels is not None:
            selected = tuple(c for c in levels[j] if c in cs)
            if not selected:
                todo.append((j+1, cell, cs, offset))
                continue
            nominations = (selected,)
        elif (fallback_selector if fallback else selector) is not None:
            active_selector = fallback_selector if fallback else selector
            selected = tuple(dict.fromkeys(active_selector(cell, cs, box)))
            if not selected or any(c not in cs for c in selected):
                raise ValueError("selector must return a nonempty sample of parent conflicts")
            nominations = (selected,)
        else:
            indices = dict.fromkeys((0, len(cs) // 2, len(cs) - 1))
            nominations = tuple((cs[i],) for i in indices)

        # Score each nomination using the exact child conflict lists. Retain
        # those lists for the winner so the accepted split is not recomputed.
        winner = None
        for selected in nominations:
            stats['proposed_splits'] += 1
            stats['proposed_sample_supports'] += len(selected)
            stats['max_sample_size'] = max(stats['max_sample_size'], len(selected))
            split_stats = Counter()
            children, arcs, walls, vertices = _subdivide(cell, selected, box, split_stats)
            stats['proposed_children'] += len(children)
            stats['proposed_stopped_segments'] += split_stats['stopped_segments']
            child_lists = []
            carries = []
            for child in children:
                remaining, carry = [], offset
                for c in cs:
                    side = circle_cell_side(child, c)
                    if side:
                        carry += weights[c][0 if side < 0 else 1]
                    else:
                        remaining.append(c)
                stats['conflict_tests'] += len(cs)
                stats['proposed_child_conflicts'] += len(remaining)
                child_lists.append(tuple(remaining))
                carries.append(carry)
            worst = max(map(len, child_lists), default=0)
            proposal = (worst, children, arcs, walls, vertices, child_lists, split_stats,
                        len(selected), carries)
            if winner is None or worst < winner[0]:
                winner = proposal
        worst, children, arcs, walls, vertices, child_lists, split_stats, sample_size, carries = winner
        if rho is not None and worst * powers[j+1] > len(all_cs):
            restart('conflicts', j+1, len(children), worst)
            continue
        if (rho is not None and not fallback and
                admitted[j+1] + len(children) > cell_budget * powers[j+1]**2):
            restart('capacity', j+1, len(children), worst)
            continue
        if rho is not None:
            admitted[j+1] += len(children)
        if rho is None and levels is None and worst >= len(cs):
            raise ValueError("selector split does not strictly shrink every child conflict list")
        stats.update(split_stats)
        stats['splits'] += 1
        stats['accepted_splits'] += 1
        stats['accepted_sample_supports'] += sample_size
        stats['accepted_child_conflicts'] += sum(map(len, child_lists))
        stats['deepest_split'] = max(stats['deepest_split'], j+1)
        for pt in vertices:
            report(offset + score(cs, pt), pt)
        for wall in walls:
            score_wall(cs, offset, *wall)
        for arc in arcs:
            score_arc(cs, offset, *arc)
        for child, remaining, carry in zip(children, child_lists, carries):
            todo.append((j+1, child, remaining, carry))
    if rho is not None:
        for level, count in admitted.items():
            stats[f'admitted_level_{level}'] = count
    stats.update(discarded)
    return best, best_point, stats
