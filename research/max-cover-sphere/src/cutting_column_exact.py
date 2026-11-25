"""Exact circle-column arithmetic using rational and nested quadratic surds.

An ``X`` is h + v*sqrt(q).  A ``Y`` at a fixed column is a rational
base plus a signed square root of an element of Q(sqrt(q)).  Comparisons
of heights require the same q; no floating-point approximations are used.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering

from exact_circle_geometry import surd_sign, two_root_sign


def _sgn(a):
    return (a > 0) - (a < 0)


def _add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _neg(a):
    return (-a[0], -a[1])


def _mul(a, b, q):
    return (a[0]*b[0] + a[1]*b[1]*q, a[0]*b[1] + a[1]*b[0])


def _sign(a, q):
    return surd_sign(a[0], a[1], q)


def _one_root_sign(a, b, s, q):
    """Sign of a + b*sqrt(s), with a, b, s in Q(sqrt(q))."""
    sa, sb, ss = _sign(a, q), _sign(b, q), _sign(s, q)
    if ss < 0:
        raise ValueError('negative radicand')
    if not ss or not sb:
        return sa
    if not sa or sa == sb:
        return sb
    norm = _add(_mul(a, a, q), _neg(_mul(_mul(b, b, q), s, q)))
    return sa * _sign(norm, q)


def _two_nested_sign(a, b, s, c, t, q):
    """Sign of a + b*sqrt(s) + c*sqrt(t), including dependencies."""
    sd = _one_root_sign(a, b, s, q)
    st, sc = _sign(t, q), _sign(c, q)
    if st < 0:
        raise ValueError('negative radicand')
    if not st or not sc:
        return sd
    if not sd or sd == sc:
        return sc
    # (a + b sqrt(s))^2 - c^2 t
    norm = _add(_add(_mul(a, a, q), _mul(_mul(b, b, q), s, q)),
                _neg(_mul(_mul(c, c, q), t, q)))
    cross = _mul((F(2), F(0)), _mul(a, b, q), q)
    return sd * _one_root_sign(norm, cross, s, q)


@total_ordering
@dataclass(frozen=True, eq=False)
class X:
    h: F
    v: F = F(0)
    q: F = F(0)

    def __post_init__(self):
        for name in ('h', 'v', 'q'):
            object.__setattr__(self, name, F(getattr(self, name)))
        if self.q < 0:
            raise ValueError('negative radicand')

    @classmethod
    def as_real(cls, r):
        return cls(r)

    def _compare(self, other):
        if isinstance(other, (int, F)):
            other = X(other)
        if not isinstance(other, X):
            return NotImplemented
        return two_root_sign(self.h - other.h, self.v, self.q,
                             -other.v, other.q)

    def __eq__(self, other):
        result = self._compare(other)
        return NotImplemented if result is NotImplemented else result == 0

    def __lt__(self, other):
        result = self._compare(other)
        return NotImplemented if result is NotImplemented else result < 0

    __hash__ = None


@dataclass(frozen=True)
class Circle:
    x: F
    y: F
    r2: F

    def __post_init__(self):
        for name in ('x', 'y', 'r2'):
            object.__setattr__(self, name, F(getattr(self, name)))
        if self.r2 <= 0:
            raise ValueError('positive squared radius required')

    @property
    def radius2(self):
        return self.r2


@dataclass(frozen=True)
class Branch:
    circle: Circle
    sign: int

    def __post_init__(self):
        if self.sign not in (-1, 1):
            raise ValueError('branch sign must be -1 or 1')


@total_ordering
@dataclass(frozen=True, eq=False)
class Y:
    x: X
    base: F
    sgn: int
    a: F
    b: F = F(0)

    def __post_init__(self):
        if not isinstance(self.x, X):
            raise TypeError('x must be an X')
        for name in ('base', 'a', 'b'):
            object.__setattr__(self, name, F(getattr(self, name)))
        if self.sgn not in (-1, 0, 1):
            raise ValueError('height sign must be -1, 0, or 1')
        if _sign((self.a, self.b), self.x.q) < 0:
            raise ValueError('negative radicand')

    @property
    def radicand(self):
        return (self.a, self.b)

    def _compare(self, other):
        if isinstance(other, (int, F)):
            other = constant_y(self.x, other)
        if not isinstance(other, Y):
            return NotImplemented
        if self.x.q != other.x.q:
            raise ValueError('height comparisons require the same q')
        z = F(0)
        return _two_nested_sign((self.base - other.base, z),
                                (F(self.sgn), z), self.radicand,
                                (F(-other.sgn), z), other.radicand, self.x.q)

    def __eq__(self, other):
        result = self._compare(other)
        return NotImplemented if result is NotImplemented else result == 0

    def __lt__(self, other):
        result = self._compare(other)
        return NotImplemented if result is NotImplemented else result < 0

    __hash__ = None


def contacts(c, d):
    """Abscissae of all real boundary intersections; concentric gives ()."""
    dx, dy = d.x - c.x, d.y - c.y
    length2 = dx*dx + dy*dy
    if not length2:
        return ()
    t = (length2 + c.r2 - d.r2) / (2*length2)
    q = c.r2 / length2 - t*t
    if q < 0:
        return ()
    h = c.x + t*dx
    if q == 0:
        return (X(h),)
    return (X(h, -dy, q), X(h, dy, q))


def extrema(c):
    return X(c.x, -1, c.r2), X(c.x, 1, c.r2)


def height(c, sign, x):
    if sign not in (-1, 1):
        raise ValueError('branch sign must be -1 or 1')
    dx = (x.h - c.x, x.v)
    rad = _add((c.r2, F(0)), _neg(_mul(dx, dx, x.q)))
    if _sign(rad, x.q) < 0:
        return None
    return Y(x, c.y, sign, *rad)


def constant_y(x, rational):
    return Y(x, rational, 0, 0, 0)


def member_sign(c, x, y):
    """Sign of circle power at (x, y), positive outside."""
    if x.q != y.x.q:
        raise ValueError('point coordinates require the same q')
    dx = (x.h - c.x, x.v)
    dy = y.base - c.y
    base = _add(_mul(dx, dx, x.q), (dy*dy - c.r2, F(0)))
    if y.sgn:
        base = _add(base, y.radicand)
    return _one_root_sign(base, (2*dy*y.sgn, F(0)), y.radicand, x.q)


def between(a, b, K):
    """Find a rational strictly between distinct scalars bounded by +/-K."""
    K = F(K)
    if K < 0:
        raise ValueError('K must be nonnegative')
    if a == b:
        raise ValueError('endpoints must be distinct')
    if b < a:
        a, b = b, a
    if a < -K or b > K:
        raise ValueError('endpoints must lie in [-K, K]')
    lo, hi = -K, K
    while True:
        mid = (lo + hi) / 2
        if mid <= a:
            lo = mid
        elif mid >= b:
            hi = mid
        else:
            return mid
