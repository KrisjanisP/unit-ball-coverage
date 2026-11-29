"""Homogeneous integer predicates for rational circles and quadratic points."""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt, lcm

from cutting_column_exact import X, Y


def _sign(a):
    return (a > 0) - (a < 0)


def sign1(a, b, q):
    """Sign of a + b sqrt(q), for nonnegative integer q."""
    if q < 0:
        raise ValueError('negative radicand')
    sa, sb = _sign(a), _sign(b)
    if not q or not sb:
        return sa
    if not sa or sa == sb:
        return sb
    return sa * _sign(a*a - b*b*q)


def sign2(a, b, p, c, q):
    """Sign of a + b sqrt(p) + c sqrt(q)."""
    sa, sc = sign1(a, b, p), _sign(c)
    if q < 0:
        raise ValueError('negative radicand')
    if not q or not sc:
        return sa
    if not sa or sa == sc:
        return sc
    return sa * sign1(a*a + b*b*p - c*c*q, 2*a*b, p)


@dataclass(frozen=True, slots=True)
class Rim:
    a: int
    b: int
    c: int
    d: int
    rad: int
    wi: int
    wo: int


@dataclass(frozen=True, slots=True)
class Mark:
    x0: int
    y0: int
    x1: int
    y1: int
    q: int
    den: int

    def __post_init__(self):
        if self.q < 0 or self.den <= 0:
            raise ValueError('nonnegative radicand and positive denominator required')


def from_records(records):
    """Group (Circle, inside weight, outside weight) records by support."""
    weights = {}
    for circle, wi, wo in records:
        if not isinstance(wi, int) or not isinstance(wo, int) or wi < 0 or wo < 0:
            raise ValueError('expected nonnegative integer weights')
        i, o = weights.get(circle, (0, 0))
        weights[circle] = i + wi, o + wo
    result = []
    for circle, (wi, wo) in weights.items():
        coeff = (Fraction(1), -2*circle.x, -2*circle.y,
                 circle.x*circle.x + circle.y*circle.y - circle.r2)
        scale = lcm(*(v.denominator for v in coeff))
        a, b, c, d = (int(v*scale) for v in coeff)
        g = gcd(gcd(a, b), gcd(c, d))
        a, b, c, d = a//g, b//g, c//g, d//g
        result.append(Rim(a, b, c, d, b*b+c*c-4*a*d, wi, wo))
    return tuple(result)


def axis(h, j):
    return (h.a*j.b-j.a*h.b, h.a*j.c-j.a*h.c, h.a*j.d-j.a*h.d)


def contacts(h, line):
    L, M, K = line
    T = L*L + M*M
    if not T:
        return ()
    H = L*h.b + M*h.c - 2*h.a*K
    Q = h.rad*T - H*H
    if Q < 0:
        return ()
    x, y = -h.b*T + L*H, -h.c*T + M*H
    den = 2*h.a*T
    if Q == 0:
        return (Mark(x, y, 0, 0, 0, den),)
    return (Mark(x, y, -M, L, Q, den), Mark(x, y, M, -L, Q, den))


def extreme(h, sign):
    if sign not in (-1, 1):
        raise ValueError('sign must be -1 or 1')
    return Mark(-h.b, -h.c, sign, 0, h.rad, 2*h.a)


def rational_point(x, y, den=1):
    return Mark(x, y, 0, 0, 0, den)


def side_on(mark, line):
    L, M, K = line
    return sign1(L*mark.x0 + M*mark.y0 + K*mark.den,
                 L*mark.x1 + M*mark.y1, mark.q)


def cmp_x(p, q):
    return sign2(p.x0*q.den-q.x0*p.den, p.x1*q.den, p.q,
                 -q.x1*p.den, q.q)


def coord_cmp(p, axis, num, den=1):
    if axis not in (0, 1) or den <= 0:
        raise ValueError('axis must be 0 or 1 and denominator positive')
    v0, v1 = (p.x0, p.x1) if axis == 0 else (p.y0, p.y1)
    return sign1(v0*den-num*p.den, v1*den, p.q)


def coords(p):
    x = X(Fraction(p.x0, p.den), Fraction(p.x1, p.den), p.q)
    y = Y(x, Fraction(p.y0, p.den), _sign(p.y1),
          Fraction(p.y1*p.y1*p.q, p.den*p.den), 0)
    return x, y


def power_at(h, p):
    x, y, den = p.x0, p.y0, p.den
    u, v, q = p.x1, p.y1, p.q
    return sign1(h.a*(x*x+y*y+q*(u*u+v*v)) + den*(h.b*x+h.c*y) + h.d*den*den,
                 2*h.a*(x*u+y*v) + den*(h.b*u+h.c*v), q)


def box_side(h, box):
    xmin, xmax, ymin, ymax, den = box
    if den <= 0 or xmin > xmax or ymin > ymax:
        raise ValueError('invalid box')
    # Distances in units of 1/(2*a*den), from the circle centre.
    xl, xr = 2*h.a*xmin+h.b*den, 2*h.a*xmax+h.b*den
    yl, yr = 2*h.a*ymin+h.c*den, 2*h.a*ymax+h.c*den
    nearx = 0 if xl <= 0 <= xr else min(abs(xl), abs(xr))
    neary = 0 if yl <= 0 <= yr else min(abs(yl), abs(yr))
    farx, fary = max(abs(xl), abs(xr)), max(abs(yl), abs(yr))
    r = h.rad*den*den
    if farx*farx + fary*fary < r:
        return -1
    if nearx*nearx + neary*neary > r:
        return 1
    return 0


def outer_box(rims):
    """Integer box strictly containing all closed disks, including the empty set."""
    bound = 1
    for h in rims:
        # isqrt(rad)+1 is strictly greater than the radius numerator.
        s = isqrt(h.rad) + 1
        bound = max(bound, (abs(h.b)+s)//(2*h.a)+1,
                    (abs(h.c)+s)//(2*h.a)+1)
    return (-bound, bound, -bound, bound, 1)
