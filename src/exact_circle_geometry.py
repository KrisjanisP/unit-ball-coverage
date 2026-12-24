"""Pure exact rational/quadratic circle predicates.

This module is production code and uses only the Python standard library.
``Circle`` is a rational circle with a covered side.  ``Point`` is
``h + v*sqrt(q)`` with rational planar vectors ``h`` and ``v`` and ``q >= 0``.
Every membership and comparison decision is sign-safe over the rationals;
``Point.drawing`` is the ONLY floating-point conversion and exists only for
reader-facing drawings.  Membership is closed: a boundary point is covered.

The definitions here are the exact historical definitions used by the audits.
Audit modules re-export these same class objects so that there is one ``Circle``
and one ``Point`` type across production and checks.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import sqrt


class NonGeneric(ValueError):
    pass


@dataclass(frozen=True)
class Circle:
    x: F
    y: F
    radius2: F
    side: int = -1  # -1 is covered interior, +1 is covered exterior.

    def __post_init__(self):
        for name in ('x', 'y', 'radius2'):
            object.__setattr__(self, name, F(getattr(self, name)))
        if self.radius2 <= 0 or self.side not in (-1, 1):
            raise ValueError('A proper positive-radius circle and a valid covered side are required')


@dataclass(frozen=True)
class Point:
    h: tuple
    v: tuple
    q: F

    def linear_sign(self, a, b, c=0):
        return surd_sign(a * self.h[0] + b * self.h[1] + c,
                         a * self.v[0] + b * self.v[1], self.q)

    def drawing(self):
        return [float(h) + float(v) * sqrt(float(self.q)) for h, v in zip(self.h, self.v)]


def sign(value):
    return (value > 0) - (value < 0)


def surd_sign(alpha, beta, q):
    """Sign(alpha + beta*sqrt(q)), q >= 0, using rational arithmetic."""
    assert q >= 0
    if q == 0 or beta == 0:
        return sign(alpha)
    if alpha == 0 or sign(alpha) == sign(beta):
        return sign(beta)
    comparison = sign(alpha * alpha - beta * beta * q)
    return sign(alpha) * comparison


def two_root_sign(a, b, p, c, q):
    """Sign of a+b*sqrt(p)+c*sqrt(q), with nonnegative p,q."""
    sa, sc = surd_sign(a, b, p), sign(c)
    if q == 0 or sc == 0:
        return sa
    if sa == 0 or sa == sc:
        return sc
    norm = surd_sign(a * a + b * b * p - c * c * q, 2 * a * b, p)
    return sa * norm


def compare_points(a, b):
    for axis in (0, 1):
        result = two_root_sign(a.h[axis] - b.h[axis], a.v[axis], a.q,
                               -b.v[axis], b.q)
        if result:
            return result
    return 0


def boundary_sign(circle, point):
    dx, dy = point.h[0] - circle.x, point.h[1] - circle.y
    vx, vy = point.v
    return surd_sign(dx * dx + dy * dy + point.q * (vx * vx + vy * vy) - circle.radius2,
                     2 * (dx * vx + dy * vy), point.q)


def covered(circles, point):
    return tuple(i for i, circle in enumerate(circles)
                 if circle.side * boundary_sign(circle, point) >= 0)


def pair_points(a, b):
    dx, dy = b.x - a.x, b.y - a.y
    length2 = dx * dx + dy * dy
    if length2 == 0:
        if a.radius2 == b.radius2:
            raise NonGeneric('Coincident circles')
        return []
    t = (length2 + a.radius2 - b.radius2) / (2 * length2)
    h = (a.x + t * dx, a.y + t * dy)
    q = a.radius2 / length2 - t * t
    if q < 0:
        return []
    if q == 0:
        raise NonGeneric('Tangent circles')
    return [Point(h, (-dy, dx), q), Point(h, (dy, -dx), q)]
