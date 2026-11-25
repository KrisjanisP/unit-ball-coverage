"""Finite exact audits of cap recursion and unordered affine-fibre enumeration.

Run with --mode quick or --mode full. The S^2 base is deliberately slow: it
recursively scores every cap boundary down to S^0, not the proposed cubic
algorithm. This is an integration test, not a complexity or correctness proof.
All sections have rational affine data; each returned point uses one square
root, with exact rational sign tests even after arbitrarily many restrictions.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'src'))
from verify import oracle
from exact_circle_geometry import surd_sign


def require(condition, detail):
    """Scientific checks must also execute under python -O."""
    if not condition:
        raise AssertionError(detail)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), F(0))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(t, a):
    return tuple(t*x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


class Section:
    # sphere |x-origin|=1 in an affine flat. Orthogonal, not normalized,
    # rational normals mean projection never introduces a square root.
    def __init__(self, origin, center=None, normals=()):
        self.origin = origin
        self.center = origin if center is None else center
        self.normals = normals
        self.r2 = F(1) - dot(sub(self.center, origin), sub(self.center, origin))
        require(self.r2 >= 0, ('negative section radius', self.r2))

    def project(self, a):
        for n in self.normals:
            a = sub(a, scale(dot(a, n)/dot(n, n), n))
        return a

    def sample(self, direction=1):
        if not self.r2:
            return (self.center, (F(0),)*len(self.center), F(0))
        for i in range(len(self.center)):
            e = tuple(F(j == i) for j in range(len(self.center)))
            v = self.project(e)
            if dot(v, v):
                return (self.center, scale(direction, v), self.r2/dot(v, v))
        raise AssertionError('positive-radius section with zero-dimensional flat')

    def boundary(self, a, b, stats):
        v = self.project(a)
        n2 = dot(v, v)
        delta = b - dot(a, self.center)
        if delta < 0 and self.normals:
            stats['negative_restricted_threshold'] += 1
        if not n2:
            stats['constant_full' if delta <= 0 else 'constant_empty'] += 1
            return None
        cmp = delta*delta - self.r2*n2
        if cmp > 0:
            stats['full' if delta < 0 else 'empty'] += 1
            return None
        if cmp == 0:
            stats['full_tangent' if delta < 0 else 'singleton'] += 1
            # A full tangent cap need not be branched, but doing so exercises
            # the lower-dimensional singleton and remains valid.
        else:
            stats['proper'] += 1
            if delta < 0 and self.normals:
                stats['proper_large_restricted'] += 1
        c = add(self.center, scale(delta/n2, v))
        return Section(self.origin, c, self.normals + (v,))


def member(cap, point):
    a, b = cap
    h, v, q = point
    require(q >= 0, ('negative radicand', point))
    return surd_sign(dot(a, h)-b, dot(a, v), q) >= 0


def score(caps, point):
    return tuple(i for i, cap in enumerate(caps) if member(cap, point))


def optimize(section, caps, stats, base=False):
    """Depth-first boundary recursion, including a separate S^2 base call."""
    dim = len(section.center) - len(section.normals) - 1
    if dim <= 2 and not base:
        stats['base_calls'] += 1
        return optimize(section, caps, stats, base=True)
    stats['base_nodes' if base else 'lift_nodes'] += 1
    best = section.sample()
    h, v, q = best
    require(dot(sub(h, section.origin), sub(h, section.origin)) + q*dot(v, v) == 1,
            ('sample off sphere', section.origin, best))
    require(dot(sub(h, section.origin), v) == 0, ('nonorthogonal sample', best))
    best_indices = score(caps, best)
    if not section.r2:
        stats['point_sections'] += 1
        return best, best_indices
    if dim == 0:
        other = section.sample(-1)
        indices = score(caps, other)
        return (other, indices) if len(indices) > len(best_indices) else (best, best_indices)
    require(dim > 0, ('invalid fibre dimension', dim))
    for cap in caps:
        child = section.boundary(*cap, stats)
        if child is not None:
            point, indices = optimize(child, caps, stats, base)
            if len(indices) > len(best_indices):
                best, best_indices = point, indices
    return best, best_indices


def solve(points, stats):
    """Anchor the unit sphere at each input point; return centre and indices."""
    points = [tuple(map(F, p)) for p in points]
    best, indices = None, ()
    for p in points:
        caps = []
        for q in points:
            v = sub(q, p)
            caps.append((v, dot(v, v)/2 + dot(v, p)))
        witness, covered = optimize(Section(p), caps, stats)
        if best is None or len(covered) > len(indices):
            best, indices = witness, covered
    return best, indices


def membership(points, witness):
    h, v, q = witness
    require(q >= 0, ('negative radicand', witness))
    return tuple(i for i, p in enumerate(points)
                 if surd_sign(F(1)-dot(sub(h, p), sub(h, p))-q*dot(v, v),
                              -2*dot(sub(h, p), v), q) >= 0)


def on_boundary(p, witness):
    h, v, q = witness
    return surd_sign(F(1)-dot(sub(h, p), sub(h, p))-q*dot(v, v),
                     -2*dot(sub(h, p), v), q) == 0


def independent(vectors):
    """Exact rational Gram-Schmidt rank test, independent of section radius."""
    normals = []
    for vector in vectors:
        for n in normals:
            vector = sub(vector, scale(dot(vector, n)/dot(n, n), n))
        if not dot(vector, vector):
            return False
        normals.append(vector)
    return True


def solve_unordered(points, dimension, stats):
    """Enumerate unordered independent site sets; optimize only S^2 fibres.

    Larger fibres are sampled once. If a prefix already cuts the sphere
    down to one point, test the remaining equalities at that point.
    """
    require(dimension >= 3, ('dimension must be at least 3', dimension))
    points = [tuple(map(F, p)) for p in points]
    require(all(len(p) == dimension for p in points), 'inconsistent dimensions')
    zero = (F(0),)*dimension
    if not points:
        stats['empty_input'] += 1
        return (zero, zero, F(0)), ()
    sites = list(dict.fromkeys(points))
    stats['original_sites'] = len(points)
    stats['distinct_sites'] = len(sites)
    best, best_indices = None, ()

    def consider(point):
        nonlocal best, best_indices
        indices = membership(points, point)
        if best is None or len(indices) > len(best_indices):
            best, best_indices = point, indices

    for size in range(1, min(len(sites), dimension - 2) + 1):
        for chosen in combinations(sites, size):
            stats[f'subsets_size_{size}'] += 1
            p = chosen[0]
            vectors = [sub(q, p) for q in chosen[1:]]
            if not independent(vectors):
                stats['rank_deficient'] += 1
                continue
            stats[f'independent_size_{size}'] += 1
            section = Section(p)
            for v in vectors:
                if not section.r2:
                    stats['early_singleton'] += 1
                    singleton = section.sample()
                    if all(on_boundary(site, singleton) for site in chosen):
                        consider(singleton)
                    else:
                        stats['empty_sections'] += 1
                    section = None
                    break
                projected = section.project(v)
                n2 = dot(projected, projected)
                require(n2 > 0, ('independent rank lost', chosen))
                delta = dot(v, v)/2 + dot(v, p) - dot(v, section.center)
                radius_cmp = delta*delta - section.r2*n2
                if radius_cmp > 0:
                    stats['empty_sections'] += 1
                    section = None
                    break
                section = Section(p, add(section.center, scale(delta/n2, projected)),
                                  section.normals + (projected,))
            if section is None:
                continue
            if not section.r2:
                stats['singleton_sections'] += 1
                point = section.sample()
                require(all(on_boundary(site, point) for site in chosen),
                        ('singleton misses defining sites', chosen, point))
                consider(point)
                continue
            dim = dimension - len(section.normals) - 1
            require(dim >= 2, ('unexpected fibre dimension', dim, chosen))
            if dim == 2:
                stats['s2_fibres'] += 1
                caps = [(sub(q, p), dot(sub(q, p), sub(q, p))/2 + dot(sub(q, p), p))
                        for q in points]
                point, indices = optimize(section, caps, stats, base=True)
                require(indices == membership(points, point),
                        ('base membership disagreement', chosen, point, indices))
            else:
                stats['sampled_larger_fibres'] += 1
                point = section.sample()
            require(all(on_boundary(site, point) for site in chosen),
                    ('fibre misses defining sites', chosen, point))
            consider(point)
    require(best is not None, 'nonempty input produced no witness')
    return best, best_indices


def direct_caps():
    # General closed caps on S^2, independent of unit-ball input constraints.
    z = (F(0),)*3
    x = (F(1), F(0), F(0))
    y = (F(0), F(1), F(0))
    cases = [([], 0), ([(z, 0), (z, 1)], 1),
             ([(x, -F(1, 2)), (scale(-1, x), -F(1, 2))], 2),
             ([(x, 1), (x, 1), (scale(-1, x), 1)], 2),
             ([(x, 0), (scale(-1, x), 0), (y, 1)], 3),
              ([(x, -1), (x, 2), (y, 1)], 2),
              ([(x, -F(1, 2))]*2 + [(scale(-1, x), F(1, 2))]*3, 5)]
    for caps, expected in cases:
        stats = Counter()
        point, indices = optimize(Section(z), caps, stats)
        require(len(indices) == expected and indices == score(caps, point),
                (caps, point, indices))
    print(f'PASS: {len(cases)} general S^2 cap edge cases, exact closed membership')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mode', choices=('quick', 'full'), default='quick')
    mode = parser.parse_args().mode
    direct_caps()
    rng = random.Random(20261124)
    recursive_totals = Counter()
    unordered_totals = Counter()
    counts = Counter()
    per_dimension = Counter()
    for d in (3, 4, 5, 6):
        z = (0,)*d
        e = (1,) + (0,)*(d-1)
        minus = (-1,) + (0,)*(d-1)
        basis = [tuple(F(j == i, 2) for j in range(d)) for i in range(d)]
        # First three collinear distinct sites cause rank-deficient triples;
        # (z, 2e, e2) encounters a singleton before its last equality.
        e2 = (0, 1) + (0,)*(d-2)
        cases = [('empty', [], False),
                 ('duplicates', [z, z, e, minus], True),
                 ('tangency', [e, minus], True),
                 ('flat', [(F(i, 2),)+(0,)*(d-1) for i in (-3, -1, 0, 1, 3)], True),
                 ('early-singleton', [z, tuple(2*x for x in e), e2], True),
                 ('dense-independent', [z] + basis[:3], True),
                 ('full-dimensional', [z] + basis, d <= 4)]
        for j in range((2 if mode == 'quick' else 10) if d < 6 else 1):
            cases.append((f'random-{j}', [tuple(F(rng.randint(-3, 3), 2) for _ in range(d))
                                          for _ in range(5)], True))
        for name, points, run_recursive in cases:
            stats = Counter()
            witness, indices = solve_unordered(points, d, stats)
            actual = membership(points, witness)
            expected = oracle(points) if points else 0
            require(indices == actual and len(indices) == expected,
                    ('unordered mismatch', d, name, points, witness, indices, actual, expected))
            if name == 'empty':
                require(witness == ((F(0),)*d, (F(0),)*d, F(0)), ('empty witness', witness))
            if name == 'dense-independent' and d == 4:
                require(stats['independent_size_2'] > 0 and stats['s2_fibres'] > 0,
                        ('missing 4D pair', stats))
            if name == 'dense-independent' and d == 5:
                require(stats['independent_size_3'] > 0 and stats['s2_fibres'] > 0,
                        ('missing 5D triple', stats))
            if name == 'early-singleton' and d == 6:
                require(len(set(points)) < d - 2 and stats['sampled_larger_fibres'] > 0,
                        ('missing m < D-2 control', stats))
            if name == 'full-dimensional':
                require(independent([sub(tuple(map(F, p)), tuple(map(F, z)))
                                     for p in points[1:]]), ('not full dimensional', d))
                counts['full_dimensional'] += 1
            if run_recursive:
                rstats = Counter()
                recursive_point, recursive_indices = solve(points, rstats)
                require(recursive_indices == membership(points, recursive_point)
                        and len(recursive_indices) == expected,
                        ('recursive mismatch', d, name, recursive_point, recursive_indices, expected))
                recursive_totals.update(rstats)
                counts['recursive_comparisons'] += 1
            unordered_totals.update(stats)
            counts['unordered_cases'] += 1
            per_dimension[d] += 1
            print(f'PASS D={d} {name}: optimum={len(indices)} center={witness} indices={indices}')
    require(recursive_totals['lift_nodes'] and recursive_totals['base_calls']
            and recursive_totals['base_nodes'], ('recursive coverage', recursive_totals))
    require(unordered_totals['rank_deficient'] and unordered_totals['early_singleton']
            and unordered_totals['singleton_sections'] and unordered_totals['empty_sections']
            and unordered_totals['proper_large_restricted'], ('unordered coverage', unordered_totals))
    print(f'PASS: distinct control counts={dict(counts)} by_dimension={dict(per_dimension)}')
    print(f'PASS: unordered section/base controls={dict(unordered_totals)}')
    print(f'PASS: recursive controls={dict(recursive_totals)}')
    print('Finite integration checks only; slow S^2 base does not implement or establish the asymptotic bound.')



if __name__ == '__main__':
    main()
