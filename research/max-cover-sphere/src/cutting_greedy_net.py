"""Finite-catalogue conditional-expectation sampler, not a range oracle.

Slots are positions, even when their hashable labels repeat. Each trace is a
Boolean mask on those positions; callers must supply the complete catalogue of
heavy traces. The relation is a complete mapping (label, label) -> bool for
this parent. No geometric construction or asymptotic bound is supplied here.
"""

from fractions import Fraction


class PreconditionError(ValueError):
    """The initial expected potential is not strictly below one."""


class GreedyNet:
    def __init__(self, slots, traces, relation, t):
        self.slots = tuple(slots)
        self.traces = tuple(tuple(mask) for mask in traces)
        self.t = t
        a = len(self.slots)
        if not a or type(t) is not int or t <= 0:
            raise ValueError("a nonempty slot list and positive integer t are required")
        if any(len(mask) != a or any(type(x) is not bool for x in mask)
               for mask in self.traces):
            raise ValueError("each trace must be a Boolean mask on all slots")
        labels = set(self.slots)
        try:
            values = {(x, y): relation[x, y] for x in labels for y in labels}
        except KeyError as exc:
            raise ValueError("relation must specify every label pair") from exc
        if (any(type(v) is not bool for v in values.values())
                or any(values[x, x] for x in labels)
                or any(values[x, y] != values[y, x] for x in labels for y in labels)):
            raise ValueError("relation must be Boolean, symmetric and zero diagonal")
        self.kernel = tuple(tuple(values[x, y] for y in self.slots) for x in self.slots)
        self.d = Fraction(sum(map(sum, self.kernel)), 2 * a * a)
        self._hits = tuple(sum(mask) for mask in self.traces)
        self._degrees = tuple(Fraction(sum(row), a) for row in self.kernel)

    def potential(self, prefix):
        """Exact conditional expected potential for a prefix of slot indices."""
        prefix = tuple(prefix)
        a = len(self.slots)
        if len(prefix) > self.t or any(type(i) is not int or not 0 <= i < a for i in prefix):
            raise ValueError("invalid prefix")
        r = self.t - len(prefix)
        missed = sum((Fraction(a - hits, a) ** r
                      for mask, hits in zip(self.traces, self._hits)
                      if not any(mask[i] for i in prefix)), Fraction(0))
        if not self.d:
            return missed
        z = sum(self.kernel[prefix[i]][prefix[j]]
                for i in range(len(prefix)) for j in range(i + 1, len(prefix)))
        expected_z = z + r * sum((self._degrees[i] for i in prefix), Fraction(0)) + r * (r - 1) * self.d
        return missed + expected_z / (4 * self.t * self.t * self.d)

    def select(self):
        """Return slot indices; reject unless the initial potential is < 1.

        The result hits every supplied trace and has Z < 4*t*t*d when d>0;
        if d=0, Z=0. Ties choose the first slot index.
        """
        if self.potential(()) >= 1:
            raise PreconditionError("initial expected potential must be strictly below 1")
        prefix = ()
        for _ in range(self.t):
            i = min(range(len(self.slots)), key=lambda j: self.potential(prefix + (j,)))
            prefix += (i,)
        return prefix
