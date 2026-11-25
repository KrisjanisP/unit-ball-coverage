"""Constant-size exact predicates for bounded ordered strip cells.

Cells and graphs use the interface of stopped_circle_depth, without importing it.
All tests are on the open cell; extrema are taken over its closure.
"""
from cutting_column_exact import X, constant_y, contacts, height, member_sign
from exact_circle_geometry import surd_sign


def circle_meets_open_cell(cell, c):
    """Whether the positive circle boundary meets the open cell (U)."""
    signs = set()
    for x in (cell.start, cell.end):
        low, high = cell.low.at(x), cell.high.at(x)
        signs.update((member_sign(c, x, low), member_sign(c, x, high)))
        y = constant_y(x, c.y)
        if low <= y <= high:
            signs.add(member_sign(c, x, y))

    x = X(c.x)
    if cell.start <= x <= cell.end:
        low, high = cell.low.at(x), cell.high.at(x)
        y = constant_y(x, c.y)
        if low <= y <= high:
            signs.add(-1)  # the centre of a positive circle
        for side in (cell.low, cell.high):
            if side.circle is None:
                signs.add(member_sign(c, x, side.at(x)))

    for side in (cell.low, cell.high):
        d = side.circle
        if d is None:
            continue
        ux, uy = c.x - d.x, c.y - d.y
        u2 = ux*ux + uy*uy
        if not u2:
            continue  # power is constant on this supporting circle
        q = d.r2 / u2
        for eps in (-1, 1):
            x = X(d.x, eps*ux, q)
            if (cell.start <= x <= cell.end
                    and eps*uy*side.sign >= 0):
                signs.add(surd_sign(d.r2 + u2 - c.r2, -2*eps*u2, q))
    return -1 in signs and 1 in signs


def circles_contact_in_open_cell(cell, c, d):
    """Whether distinct circle boundaries have a contact in the open cell (V)."""
    for x in contacts(c, d):
        if not cell.start < x < cell.end:
            continue
        low, high = cell.low.at(x), cell.high.at(x)
        for sign in (-1, 1):
            y = height(c, sign, x)
            if y is not None and low < y < high and member_sign(d, x, y) == 0:
                return True
    return False
