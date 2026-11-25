"""Audit the recursive sign rule on nested quadratic real extensions.

Ring operations use exact rational coefficients. An independent rational
interval evaluator checks signs of nonzero random elements. This is a
fixed-height kernel experiment, not the proposed geometric predicate layer.
"""

from fractions import Fraction as F
from math import isqrt
import random


class Rational:
    def value(self, n):
        return F(n)

    def add(self, a, b):
        return a + b

    def neg(self, a):
        return -a

    def mul(self, a, b):
        return a * b

    def sign(self, a):
        return (a > 0) - (a < 0)

    def interval(self, a, bits):
        return a, a


def interval_mul(x, y):
    products = [a * b for a in x for b in y]
    return min(products), max(products)


def sqrt_interval(x, bits):
    """Outward dyadic bounds, with integer square root, no floating point."""
    scale = 2 ** bits
    lo, hi = max(F(0), x[0]), max(F(0), x[1])
    lower = isqrt((lo.numerator * scale * scale) // lo.denominator)
    upper = isqrt((hi.numerator * scale * scale) // hi.denominator) + 1
    return F(lower, scale), F(upper, scale)


class Quadratic:
    def __init__(self, lower, c):
        assert lower.sign(c) >= 0
        self.lower, self.c = lower, c

    def value(self, n):
        return self.lower.value(n), self.lower.value(0)

    def add(self, x, y):
        return tuple(self.lower.add(a, b) for a, b in zip(x, y))

    def neg(self, x):
        return tuple(self.lower.neg(a) for a in x)

    def mul(self, x, y):
        r = self.lower
        a, b = x
        d, e = y
        return (r.add(r.mul(a, d), r.mul(r.mul(b, e), self.c)),
                r.add(r.mul(a, e), r.mul(b, d)))

    def sign(self, x):
        r = self.lower
        a, b = x
        sa, sb, sc = r.sign(a), r.sign(b), r.sign(self.c)
        if sc == 0 or sb == 0:
            return sa
        if sa == 0 or sa == sb:
            return sb
        norm = r.add(r.mul(a, a), r.neg(r.mul(r.mul(b, b), self.c)))
        return sa * r.sign(norm)

    def interval(self, x, bits):
        r = self.lower
        ai = r.interval(x[0], bits)
        bi = r.interval(x[1], bits)
        root = sqrt_interval(r.interval(self.c, bits), bits)
        product = interval_mul(bi, root)
        return ai[0] + product[0], ai[1] + product[1]


def random_element(ring, rng):
    if isinstance(ring, Rational):
        return F(rng.randint(-5, 5), rng.randint(1, 5))
    return random_element(ring.lower, rng), random_element(ring.lower, rng)


def interval_sign(ring, x):
    for bits in (8, 16, 32, 64, 128, 256):
        lo, hi = ring.interval(x, bits)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
    raise AssertionError("Independent interval check did not separate this nonzero value")


def main():
    q = Rational()
    k1 = Quadratic(q, F(2))
    k2 = Quadratic(k1, (F(3), F(1)))  # sqrt(3 + sqrt(2))
    k3 = Quadratic(k2, ((F(4), F(0)), (F(1), F(0))))
    reducible = Quadratic(k1, (F(3), F(2)))  # sqrt((1 + sqrt(2))^2)
    zero_root = Quadratic(k1, (F(0), F(0)))
    assert reducible.sign(((F(-1), F(-1)), (F(1), F(0)))) == 0
    assert zero_root.sign(((F(0), F(0)), (F(3), F(4)))) == 0
    rng = random.Random(20261111)
    checks = 0
    for ring in (k1, k2, k3, reducible, zero_root):
        for _ in range(100):
            x, y = random_element(ring, rng), random_element(ring, rng)
            for z in (x, ring.add(x, y), ring.mul(x, y)):
                actual = ring.sign(z)
                if actual:
                    assert actual == interval_sign(ring, z)
                    checks += 1
            assert ring.sign(ring.add(x, ring.neg(x))) == 0
    print(f"PASS: {checks} nonzero tower signs checked by independent rational intervals")
    print("PASS: 500 cancellation identities, reducible radicals, and zero radicands")
    print("Heights 1-3; no division or infinitesimal geometric kernel is implemented.")


if __name__ == '__main__':
    main()
