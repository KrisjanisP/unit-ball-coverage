"""A constructive hereditary overcatalogue for the two cutting ranges.

This is the deliberately expensive, data-independent fallback, not a list of
just the cells seen by a trial split. It works over rational input circles;
it need not recover a query realizing an extra mask. See
benchmarks/three_d/IMPLEMENTATION.md for the bound and geometric derivation.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


POLY_DEGREE = 8
FORMS = 512
DIM = comb(POLY_DEGREE + 3, 3)
DEGREE = DIM * FORMS
LOG2_C = 3**FORMS + 2*DEGREE + 2


def _rref(rows, width):
    mat = [list(map(Fraction, r)) for r in rows]
    pivots = []
    for col in range(width):
        j = len(pivots)
        i = next((i for i in range(j, len(mat)) if mat[i][col]), None)
        if i is None:
            continue
        mat[j], mat[i] = mat[i], mat[j]
        a = mat[j][col]
        mat[j] = [v / a for v in mat[j]]
        for k, row in enumerate(mat):
            if k != j and row[col]:
                a = row[col]
                mat[k] = [v - a*u for v, u in zip(row, mat[j])]
        pivots.append(col)
        if len(pivots) == len(mat):
            break
    return mat[:len(pivots)], pivots


def linear_signs(rows):
    """All feasible (+ mask, - mask) pairs of one homogeneous linear form.

    In the essential central arrangement enumerate its signed rays, then
    close under addition of compatible rays. This includes lower-dimensional
    faces (equalities), repeated rows, zero rows and the zero form.
    """
    rows = tuple(map(tuple, rows))
    if not rows:
        return {(0, 0)}
    _, cols = _rref(rows, len(rows[0]))
    rank = len(cols)
    if not rank:
        return {(0, 0)}
    points = [tuple(row[j] for j in cols) for row in rows]
    rays = set()
    for supports in combinations(points, rank - 1):
        rr, pivots = _rref(supports, rank)
        if len(pivots) != rank - 1:
            continue
        free = next(i for i in range(rank) if i not in pivots)
        v = [0] * rank
        v[free] = 1
        for row, col in zip(rr, pivots):
            v[col] = -row[free]
        pos = neg = 0
        for i, p in enumerate(points):
            z = sum(a*b for a, b in zip(p, v))
            if z > 0:
                pos |= 1 << i
            elif z < 0:
                neg |= 1 << i
        rays.update(((pos, neg), (neg, pos)))
    seen, todo = {(0, 0)}, [(0, 0)]
    while todo:
        a, b = todo.pop()
        for x, y in rays:
            if a & y or b & x:
                continue
            key = a | x, b | y
            if key not in seen:
                seen.add(key)
                todo.append(key)
    return seen


def affine_signs(rows, dimension):
    """All realizable ternary signs of rational affine forms.

    Each row is (constant, coefficient_1, ..., coefficient_dimension).
    Homogenize, enumerate the central arrangement, and retain precisely the
    faces on which the homogenizing coordinate is positive. Division by that
    coordinate gives a point in affine space, including on equality faces.
    This is an exact, intentionally small-instance reference enumerator, not
    the polynomial-space construction used by the general catalogue.
    """
    if dimension < 0:
        raise ValueError("negative dimension")
    rows = tuple(tuple(Fraction(x) for x in row) for row in rows)
    if any(len(row) != dimension + 1 for row in rows):
        raise ValueError("wrong affine row width")
    anchor = (Fraction(1),) + (Fraction(0),) * dimension
    bit = 1 << len(rows)
    return {(pos ^ bit, neg) for pos, neg in linear_signs(rows + (anchor,))
            if pos & bit}


def _unions(blocks):
    # Iterate subsets without crossing Python's recursion limit; the mask of
    # class i is switched only when bit i flips in a binary Gray code.
    mask = 0
    yield mask
    for i in range(1, 1 << len(blocks)):
        mask ^= blocks[(i & -i).bit_length() - 1]
        yield mask


def boolean_masks(rows, tests):
    """Masks of arbitrary Boolean functions of <= tests ternary signs.

    Rows start with the constant feature 1. Equal rows always receive the
    same signs, including on padded multisets.
    """
    rows = tuple(map(tuple, rows))
    if tests < 0:
        raise ValueError("negative number of tests")
    all_bits = (1 << len(rows)) - 1
    classes = {}
    for i, row in enumerate(rows):
        if not row or row[0] != 1:
            raise ValueError("expected an affine feature vector starting with 1")
        classes[row] = classes.get(row, 0) | (1 << i)
    groups = tuple(classes.values())
    # A zero hyperplane can isolate each distinct point: choose a generic
    # normal avoiding the finitely many directions perpendicular to a difference.
    if len(groups) <= tests + 1:
        yield from _unions(groups)
        return
    # A partition is a sorted tuple of masks; no need to retain the queries.
    seen = {(all_bits,)}
    frontier = seen.copy()
    signs = linear_signs(rows)
    for _ in range(tests):
        pending = set()
        for partition in frontier:
            for pos, neg in signs:
                pieces = (pos, neg, all_bits ^ (pos | neg))
                refined = tuple(sorted(block & part for block in partition
                                       for part in pieces if block & part))
                if len(refined) == len(groups):
                    yield from _unions(groups)
                    return
                if refined not in seen:
                    pending.add(refined)
        if not pending:
            break
        seen.update(pending)
        frontier = pending
    # There are <= 3**tests blocks per partition, independent of slot count.
    masks = set()
    for partition in seen:
        for mask in _unions(partition):
            if mask not in masks:
                masks.add(mask)
                yield mask


def catalogue(slots):
    """One overcatalogue covers both open-cell U and contact-neighbour V."""
    powers = range(POLY_DEGREE + 1)
    def row(c):
        x, y, s = ([a**i for i in powers] for a in (c.x, c.y, c.r2))
        return tuple(x[i]*y[j]*s[k] for i in powers
                     for j in range(POLY_DEGREE + 1 - i)
                     for k in range(POLY_DEGREE + 1 - i - j))
    return boolean_masks((row(c) for c in slots), FORMS)


def paper_selector(rho, stats):
    from cutting_cell_predicates import circles_contact_in_open_cell
    from cutting_merge_net import select_supports

    def select(cell, circles, box):
        details = {}
        picked = select_supports(circles, rho, catalogue,
                                 lambda c, d: c != d and circles_contact_in_open_cell(cell, c, d),
                                 LOG2_C, DEGREE, stats=details)
        stats['net_' + details['path']] += 1
        return picked
    return select


@lru_cache(maxsize=1)
def sufficient_rho():
    """A conservative explicit factor for the fallback's global cell bound."""
    from cutting_merge_net import logarithmic_parameters

    rho = 1 << (2*(LOG2_C.bit_length() + 64))
    while True:
        t = logarithmic_parameters(LOG2_C, DEGREE, rho, 0)[-1]
        # 256*(1+t+t²/(4*rho)) <= rho²/2, with no rounding.
        if 512*(4*rho*(1+t) + t*t) <= 4*rho**3:
            return rho
        rho *= 2
