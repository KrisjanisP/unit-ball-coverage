"""Finite rational audit of projection and intrinsic unit-ball coverage.

Support enumeration is exponential and is used only on these tiny examples.
The general projection and minimum-enclosing-ball arguments are not proved here.
Run with python3 and python3 -O; all checks remain active.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import oracle, solve_linear


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(t, v):
    return tuple(t * x for x in v)


def covered(points, center):
    return tuple(i for i, p in enumerate(points) if dot(sub(p, center), sub(p, center)) <= 1)


def witness(points, weights):
    """Return a best support circumcenter in the recovered diagonal metric."""
    def inner(a, b):
        return sum((w * x * y for w, x, y in zip(weights, a, b)), F(0))

    def metric_covered(center):
        return tuple(i for i, p in enumerate(points)
                     if inner(sub(p, center), sub(p, center)) <= 1)

    d = len(points[0])
    best = None
    for size in range(1, min(d + 1, len(points)) + 1):
        for support in combinations(points, size):
            p = support[0]
            vectors = [sub(q, p) for q in support[1:]]
            coeff = solve_linear([[inner(a, b) for b in vectors] for a in vectors],
                                 [inner(a, a) / 2 for a in vectors])
            if coeff is None:
                continue
            center = tuple(p[j] + sum((t * v[j] for t, v in zip(coeff, vectors)), F(0))
                           for j in range(d))
            if inner(sub(center, p), sub(center, p)) > 1:
                continue
            indices = metric_covered(center)
            if best is None or len(indices) > len(best[1]):
                best = center, indices
    require(best is not None, 'nonempty input has no witness')
    return best


def hull_basis(points):
    """Orthogonal rational basis for the actual affine hull, not the given k-flat."""
    basis = []
    for p in points[1:]:
        v = sub(p, points[0])
        for b in basis:
            v = sub(v, scale(dot(v, b) / dot(b, b), b))
        if dot(v, v):
            basis.append(v)
    return basis


def project(center, origin, basis):
    v = sub(center, origin)
    result = origin
    for b in basis:
        result = add(result, scale(dot(v, b) / dot(b, b), b))
    return result


def coordinates(point, origin, basis):
    return tuple(dot(sub(point, origin), b) / dot(b, b) for b in basis)


def lift(coords, origin, basis):
    return tuple(origin[j] + sum((x * b[j] for x, b in zip(coords, basis)), F(0))
                 for j in range(len(origin)))


def tetrahedron_projections():
    """Compare the ambient optimum with a fixed list of projected instances."""
    points = [scale(F(3, 5), tuple(map(F, signs))) for signs in
              [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]
    zero = (F(0),) * 3
    require(all(dot(p, p) == F(27, 25) for p in points), 'tetrahedron norms')
    require(scale(F(1, 4), tuple(sum(p[j] for p in points) for j in range(3))) == zero,
            'tetrahedron centroid')
    for face in combinations(points, 3):
        center = scale(F(1, 3), tuple(sum(p[j] for p in face) for j in range(3)))
        require(all(dot(sub(p, center), sub(p, center)) == F(24, 25) for p in face),
                'tetrahedron face distances')
    ambient_best = oracle(points)
    require(ambient_best == 3, ('tetrahedron ambient optimum', ambient_best))

    # Planes n.(x - origin) = 0. Keep the four labels even if projections coincide.
    origin = tuple(map(F, (2, -1, 3)))
    normals = [(1, 0, 0), (1, 1, 1), (1, 2, 3), (0, 1, 1)]
    for raw_normal in normals:
        normal = tuple(map(F, raw_normal))
        projected = [sub(p, scale(dot(sub(p, origin), normal) / dot(normal, normal), normal))
                     for p in points]
        require(all(dot(sub(p, origin), normal) == 0 for p in projected),
                ('projection not in plane', raw_normal))
        center, indices = witness(projected, (F(1),) * 3)
        projected_best = oracle(projected)
        require(projected_best == 4 and indices == (0, 1, 2, 3)
                and covered(projected, center) == indices
                and dot(sub(center, origin), normal) == 0,
                ('projected optimum', raw_normal, projected_best, indices))
        if raw_normal == (0, 1, 1):
            require(projected[0] == projected[1], 'edge-normal projections should coincide')
        print(f'PASS tetrahedron normal={raw_normal}: ambient={ambient_best} '
              f'projected={projected_best} indices={indices}')
    print('PASS tetrahedron: exact finite projections only, not a proof for all orientations')


def main():
    # A rational 4D Hadamard orthonormal frame: no nonzero axis is a
    # coordinate axis. The last vector is normal to the embedded 3-flat.
    frame = [tuple(F(x, 2) for x in row) for row in
             [(1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1)]]
    require(all(dot(a, b) == int(i == j) for i, a in enumerate(frame)
                for j, b in enumerate(frame)), 'frame is not isometric')
    origin = tuple(map(F, (3, -2, 1, 4)))
    cases = [
        ('point', 0, [(), (), ()], 0, 3),
        ('line-tangent-exterior', 1, [(-1,), (1,), (0,), (0,), (4,)], 1, 4),
        ('plane', 2, [(-1, 0), (1, 0), (0, 0), (0, 0), (0, 3)], 2, 4),
        ('plane-lower-rank', 2, [(-1, 0), (1, 0), (0, 0), (0, 0), (4, 0)], 1, 4),
        ('plane-unique-shifted', 2, [(2, 1), (4, 1), (3, F(3, 2)), (3, 1)], 2, 4),
        ('plane-tilted-line', 2, [(0, 0), (1, 1), (2, 2)], 1, 2),
        ('three-space', 3, [(-1, 0, 0), (1, 0, 0), (0, 0, 0),
                            (0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 4)], 3, 6),
        ('three-space-lower-rank', 3, [(-1, 0, 0), (1, 0, 0), (0, 0, 0),
                                       (0, 0, 0), (0, 3, 0)], 2, 4),
        ('three-space-point', 3, [(0, 0, 0)] * 3, 0, 3),
    ]
    for name, k, raw, rank, expected in cases:
        intrinsic = [tuple(map(F, p)) for p in raw]
        ambient = [tuple(origin[j] + sum((p[i] * frame[i][j] for i in range(k)), F(0))
                         for j in range(4)) for p in intrinsic]
        basis = hull_basis(ambient)
        require(len(basis) == rank, (name, 'rank', len(basis)))
        weights = tuple(dot(b, b) for b in basis)
        require(all(dot(a, b) == 0 for a, b in combinations(basis, 2)),
                (name, 'frame not orthogonal'))
        coords = [coordinates(p, ambient[0], basis) for p in ambient]
        require(all(lift(q, ambient[0], basis) == p for q, p in zip(coords, ambient)),
                (name, 'site round trip'))
        center, indices = witness(coords, weights)
        ambient_center = lift(center, ambient[0], basis)
        ambient_best = oracle(ambient)
        # The old embedding coordinates provide a further independent count,
        # not the coordinates used by the recovered-frame solver.
        embedding_best = oracle(intrinsic if k else [(F(0),) for _ in intrinsic])
        require(len(indices) == embedding_best == ambient_best == expected,
                (name, 'optima', indices, embedding_best, ambient_best, expected))
        require(covered(ambient, ambient_center) == indices, (name, 'ambient witness', indices))
        require(project(ambient_center, ambient[0], basis) == ambient_center,
                (name, 'witness not in actual hull'))
        if name == 'plane-unique-shifted':
            # Nonvacuity: the distance-two pair forces its midpoint as the
            # unique center covering all sites, and that midpoint is not the
            # recovered affine origin (the first input site).
            midpoint = scale(F(1, 2), add(ambient[0], ambient[1]))
            delta = sub(ambient[1], ambient[0])
            require(dot(delta, delta) == 4 and ambient_center == midpoint
                    and ambient_center != ambient[0] and ambient_center != origin
                    and len(indices) == len(ambient),
                    (name, 'unique shifted witness'))
            print('PASS nonvacuity: distance-two pair forces unique shifted full-rank witness')
        if name == 'plane-tilted-line':
            # Nonvacuity: coordinates of site 1 are 1, but the recovered
            # basis has squared norm 2. Unit weights would include it at site 0.
            wrong = covered(coords, coords[0])
            actual = covered(ambient, ambient[0])
            require(rank < k and weights == (F(2),) and wrong != actual
                    and 1 in wrong and 1 not in actual,
                    (name, 'metric nonvacuity', weights, wrong, actual))
            print(f'PASS nonvacuity: unit metric indices={wrong}, correct indices={actual}')
        # Test arbitrary centres, both in and out of the actual hull, including
        # the witness and a normal perturbation. Verify Pythagoras per index.
        probes = [ambient_center, add(ambient_center, frame[3]), origin,
                  tuple(map(F, (0, 0, 0, 0))),
                  add(ambient[0], scale(F(1, 2), frame[0]))]
        for c in probes:
            projected = project(c, ambient[0], basis)
            displacement = sub(c, projected)
            require(all(dot(displacement, b) == 0 for b in basis), (name, 'orthogonality'))
            for p in ambient:
                require(dot(sub(c, p), sub(c, p)) ==
                        dot(sub(projected, p), sub(projected, p)) + dot(displacement, displacement),
                        (name, 'Pythagoras', c, p))
            require(set(covered(ambient, c)) <= set(covered(ambient, projected)),
                    (name, 'lost index', c))
        print(f'PASS {name}: k={k} actual-rank={rank} D=4 optimum={expected} '
              f'ambient-center={ambient_center} indices={indices}')
    print(f'PASS {len(cases)} finite cases; exact rational checks, not a proof or benchmark')
    tetrahedron_projections()


if __name__ == '__main__':
    main()
