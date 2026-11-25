"""Rational one-call maximum hyperplane incidence to unit-ball construction.

Input is a sequence of integer D-vectors, D >= 2; repetitions are labels,
not discarded. The rational target has exact optimum n+h, where h is
the largest source hyperplane occupancy, and decision threshold n+D+1.
Supply a rational type such as gmpy2.mpq as ``Q`` for
large exact computations; the default is fractions.Fraction. No roots,
rounding, or geometry-changing precision cutoff are used.

The reduction's converse is a mathematical determinant-gap argument, not
proved by this implementation or by its finite audit.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import factorial


@dataclass(frozen=True)
class LensInstance:
    dimension: int
    origin: tuple
    B: int
    L: int
    R: object
    normals: tuple
    approximations: tuple
    errors: tuple
    pairs: tuple
    threshold: int


def _data(points, dimension):
    points = tuple(tuple(p) for p in points)
    d = len(points[0]) if points and dimension is None else dimension
    if type(d) is not int or d < 2:
        raise ValueError('need D >= 2 (supply dimension for an empty input)')
    if any(len(p) != d or any(type(v) is not int for v in p) for p in points):
        raise ValueError('points must be equally sized integer vectors')
    return points, d


def reduce_affine(points, Q=Fraction, *, dimension=None):
    """Construct the 2n exact target coordinates and their decision threshold.

    Newton iteration is stopped only once the specified exact error bound
    holds, or after J steps, 2**J >= 8*(D+1)**2. The latter bound is checked,
    not assumed. The integers may become very large even for small inputs.
    """
    points, d = _data(points, dimension)
    u = max(1, max((abs(v) for p in points for v in p), default=0))
    t = 32 * factorial(d + 1) * (1 + u) ** d
    origin = tuple(t ** j for j in range(1, d + 1))
    b = t ** ((d + 1) ** 2)
    length = b ** 4
    radius = Q(length) + Q(b * b, length)
    jmax = (8 * (d + 1) ** 2 - 1).bit_length()
    normals, approximations, errors, pairs = [], [], [], []
    for p in points:
        a = tuple(o - v for o, v in zip(origin, p))
        h = a[-1]
        if h <= 0:
            raise ArithmeticError('origin height is not positive')
        z = sum((Q(v, h) ** 2 for v in a[:-1]), Q(0))
        g = Q(1)
        for _ in range(jmax):
            g = g * (3 - (1 + z) * g * g) / 2
            e = 1 - (1 + z) * g * g
            if 0 <= e <= Q(1, length * length):
                break
        else:
            raise ArithmeticError('Newton error bound not reached')
        norm2 = sum(v * v for v in a)
        midpoint = tuple(Q(v, norm2) for v in a)
        delta = tuple(length * g * Q(v, h) for v in a)
        pair = tuple(tuple((m + sign * v) / radius
                           for m, v in zip(midpoint, delta))
                     for sign in (-1, 1))
        normals.append(a)
        approximations.append(g)
        errors.append(e)
        pairs.append(pair)
    return LensInstance(d, origin, b, length, radius, tuple(normals),
                        tuple(approximations), tuple(errors), tuple(pairs),
                        len(points) + d + 1)


def recover_hyperplane(points, covered_labels, *, dimension=None):
    """Recover (normal, offset, source indices) from *optimal* target labels.

    Target labels 2*i and 2*i+1 are the two copies of source index i.
    This checks the incidence certificate, not optimality of a supplied ball.
    """
    points, d = _data(points, dimension)
    flags = [False] * (2*len(points))
    for i in covered_labels:
        if type(i) is not int or not 0 <= i < len(flags) or flags[i]:
            raise ValueError('invalid or duplicate target label')
        flags[i] = True
    if any(not (a or b) for a, b in zip(flags[::2], flags[1::2])):
        raise ValueError('an optimal label set must hit every pair')
    ids = tuple(i for i in range(len(points)) if flags[2*i] and flags[2*i+1])
    if points and not ids:
        raise ValueError('no doubled pair')
    basis = {}
    for i in ids:
        row = list(map(Fraction, points[i])) + [Fraction(1)]
        for j in sorted(basis):
            if row[j]:
                row = [a-row[j]*b for a, b in zip(row, basis[j])]
        pivot = next((j for j, a in enumerate(row) if a), None)
        if pivot is not None:
            basis[pivot] = [a/row[pivot] for a in row]
    free = next((j for j in range(d+1) if j not in basis), None)
    if free is None:
        raise ValueError('doubled sites do not lie on a proper hyperplane')
    x = [Fraction(0)] * (d+1)
    x[free] = Fraction(1)
    for j in sorted(basis, reverse=True):
        x[j] = -sum(a*b for a, b in zip(basis[j][j+1:], x[j+1:]))
    normal, offset = tuple(x[:-1]), -x[-1]
    incident = tuple(i for i, p in enumerate(points) if sum(a*b for a, b in zip(normal, p)) == offset)
    if not any(normal) or incident != ids:
        raise ValueError('recovered incidences do not match the doubled labels')
    return normal, offset, ids
