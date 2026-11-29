"""Budgeted exact closed-box trial for weighted disk/exterior depth.

This is a trial, not the worst-case planar solver.  A budget exception means
that the caller must run its exact fallback.  All pruning bounds include both
weights of a conflicting support, since its boundary belongs to both sides.
"""

from packed_circle import (axis, box_side, contacts, coord_cmp, extreme,
                           outer_box, power_at, rational_point, side_on)

# Primitive-work allowance, deliberately independent of the input geometry.
WORK_FACTOR = 128
MAX_DEPTH = 18
LEAF_CONFLICTS = 8


class TrialBudgetExceeded(RuntimeError):
    """The exact trial did not finish within its quadratic work allowance."""


def solve(rims, *, floor=-1, stats=None, split=True):
    """Return an improving exact witness, or ``(floor, None)`` if none exists.

    ``wi`` and ``wo`` must be nonnegative.  Boxes and their two children are
    closed.  The finite global candidate theorem is applied by retaining each
    origin/extremum/contact in every closed leaf containing it; no artificial
    box-edge candidates are required.
    """
    rims = list(rims)
    n = len(rims)
    if any(type(w) is not int or w < 0
           for h in rims for w in (h.wi, h.wo)):
        raise ValueError('weights must be nonnegative integers')
    counts = dict(splits=0, max_depth=0, skipped_cells=0, leaves=0,
                  candidate_rescans=0, candidate_pairs=0, box_scans=0,
                  budget_fallback=0, work=0)
    if stats is not None:
        stats.update(counts)
    limit = WORK_FACTOR * (n + 1) ** 2

    def charge(k=1):
        counts['work'] += k
        if counts['work'] > limit:
            counts['budget_fallback'] += 1
            if stats is not None:
                stats.update(counts)
            raise TrialBudgetExceeded('closed-box trial work limit exceeded')

    best, winner = floor, None
    totals = [h.wi + h.wo for h in rims]

    def evaluate(mark, ids, offset, upper):
        nonlocal best, winner
        counts['candidate_rescans'] += 1
        value = offset
        remaining = upper - offset
        for i in ids:
            charge()
            h = rims[i]
            remaining -= totals[i]
            sign = power_at(h, mark)
            value += h.wi if sign < 0 else h.wo if sign > 0 else totals[i]
            if value + remaining <= best:
                return
        if value > best:
            best, winner = value, mark

    ids = list(range(n))
    upper = sum(totals)
    evaluate(rational_point(0, 0), ids, 0, upper)
    if n == 0 or upper <= best:
        if stats is not None:
            stats.update(counts)
        return best, winner

    root = outer_box(rims)

    def in_box(mark, box):
        xmin, xmax, ymin, ymax, den = box
        charge(4)
        return (coord_cmp(mark, 0, xmin, den) >= 0 and
                coord_cmp(mark, 0, xmax, den) <= 0 and
                coord_cmp(mark, 1, ymin, den) >= 0 and
                coord_cmp(mark, 1, ymax, den) <= 0)

    def classify(box, parent, offset):
        conflicts = []
        bound = offset
        for i in parent:
            charge()
            counts['box_scans'] += 1
            h = rims[i]
            side = box_side(h, box)
            if side == 0:
                conflicts.append(i)
                bound += totals[i]
            else:
                weight = h.wi if side < 0 else h.wo
                offset += weight
                bound += weight
        return conflicts, offset, bound

    def leaf(box, conflicts, offset, bound):
        nonlocal best, winner
        counts['leaves'] += 1
        if bound <= best:
            return
        root_leaf = box == root
        for pos, i in enumerate(conflicts):
            # On support i every other power sign is its radical-axis sign.
            # Hoist these O(k) axes for all of i's candidates.
            if bound <= best:
                return
            lines = {j: axis(rims[i], rims[j]) for j in conflicts if j != i}
            charge(len(conflicts))
            others = [(j, lines[j], rims[j].wi, rims[j].wo) for j in conflicts if j != i]

            def on_rim(mark, other=None):
                nonlocal best, winner
                # Both defining supports already get their full boundary weight.
                # Start from the optimistic score and subtract what the other
                # tests disprove. A tie with the incumbent cannot improve it.
                value = bound
                used = 0
                for j, line, wi, wo in others:
                    used += 1
                    if j != other:
                        side = side_on(mark, line)
                        if side:
                            value -= wo if side < 0 else wi
                            if value <= best:
                                break
                charge(used+1)
                counts['candidate_rescans'] += 1
                if value > best:
                    best, winner = value, mark

            point = extreme(rims[i], 1)
            if root_leaf or in_box(point, box):
                on_rim(point)
            for j in conflicts[pos + 1:]:
                charge()
                counts['candidate_pairs'] += 1
                for point in contacts(rims[i], lines[j]):
                    if root_leaf or in_box(point, box):
                        on_rim(point, j)

    # outer_box strictly contains every disk, so every rim conflicts with it.
    stack = [(root, ids, 0, upper, 0)]
    while stack:
        box, conflicts, offset, bound, depth = stack.pop()
        counts['max_depth'] = max(counts['max_depth'], depth)
        if bound <= best:
            counts['skipped_cells'] += 1
            continue
        xmin, xmax, ymin, ymax, den = box
        # Centres are feasible witnesses even when no global mark is nearby.
        if depth:  # The symmetric root's centre was already scored.
            centre = rational_point(xmin + xmax, ymin + ymax, 2 * den)
            evaluate(centre, conflicts, offset, bound)
        if bound <= best:
            counts['skipped_cells'] += 1
            continue
        if not split or len(conflicts) <= LEAF_CONFLICTS or depth >= MAX_DEPTH:
            leaf(box, conflicts, offset, bound)
            continue
        if xmax - xmin >= ymax - ymin:
            mid = xmin + xmax
            children = [(2*xmin, mid, 2*ymin, 2*ymax, 2*den),
                        (mid, 2*xmax, 2*ymin, 2*ymax, 2*den)]
        else:
            mid = ymin + ymax
            children = [(2*xmin, 2*xmax, 2*ymin, mid, 2*den),
                        (2*xmin, 2*xmax, mid, 2*ymax, 2*den)]
        if children[0] == box or children[1] == box:
            leaf(box, conflicts, offset, bound)
            continue
        # Classify now so a nonshrinking split cannot cause an unproductive
        # chain.  Reclassification on pop is avoided by passing child records.
        records = []
        for child in children:
            child_ids, child_offset, child_bound = classify(child, conflicts, offset)
            records.append((child, child_ids, child_offset, child_bound))
        if all(len(record[1]) == len(conflicts) for record in records):
            leaf(box, conflicts, offset, bound)
            continue
        counts['splits'] += 1
        # Higher bound first; deterministic child order breaks ties.
        records.sort(key=lambda r: r[3])
        for child, child_ids, child_offset, child_bound in records:
            if child_bound <= best:
                counts['skipped_cells'] += 1
            else:
                # Already-classified IDs remain unresolved in this child.
                stack.append((child, child_ids, child_offset, child_bound, depth + 1))
    if stats is not None:
        stats.update(counts)
    return best, winner
