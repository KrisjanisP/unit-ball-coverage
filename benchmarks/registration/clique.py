#!/usr/bin/env python3
"""Exact fixed-pose registration clique benchmark; standard library only.

Run:    python3 -B clique.py INPUT_DIR > clique.json
Check:  python3 -B clique.py INPUT_DIR --verify clique.json

The reference block is sets[id == "reference"].pose, a row-major 4x4.
Use only its top-left 3x3 A, without refitting or orthogonalizing it.
Use every labelled target - A*source, including coincident translations.
The radius r is evidence.diagnosticTolerance. Ignore any input clique,
edge count, and inlier indices. Both distance tests include equality.

A report gives a clique witness and a proof that no larger clique exists
in the distance-2r graph. For the upper bound, first discard vertices by
peeling degrees below core_degree <= bound. A clique larger than bound
survives every such deletion. Start the proof with the remaining vertices.
At each node, branches [[id, child], ...] split off cliques containing id:
the child sees its neighbors among the current candidates, and subsequent
branches don't see id. The remaining candidates are covered by independent
sets ("colors"); candidates not listed there are singleton colors. A null
proof instead bounds by the number of candidates. In either case add the
number of selected vertices on the current path to get the upper bound.

The arithmetic mean of the returned clique is reported as exact rational
strings and is scored at radius r over all proposals. Clique optimality
does not imply optimality or even coverage of the entire clique at that mean.
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path


@dataclass(frozen=True)
class Instance:
    ids: tuple
    points: tuple
    scale: int
    radius: int
    sha256: str


def require(condition, message):
    if not condition:
        raise ValueError(message)


def invalid_constant(text):
    raise ValueError(f'not a finite JSON number: {text}')


def load_json(raw):
    return json.loads(raw, parse_float=Decimal, parse_constant=invalid_constant)


def rational(value):
    require(type(value) in (int, Decimal), 'expected a JSON number')
    return Fraction(value)


def load_instance(path):
    raw = path.read_bytes()
    data = load_json(raw)
    references = [s for s in data['sets'] if s['id'] == 'reference']
    require(len(references) == 1, 'expected a single reference set')
    pose = references[0]['pose']
    require(len(pose) == 16, 'expected a flat row-major 4x4 reference pose')
    a = [tuple(rational(x) for x in pose[i:i+3]) for i in (0, 4, 8)]
    radius = rational(data['evidence']['diagnosticTolerance'])
    require(radius > 0, 'expected a positive diagnostic tolerance')

    proposals = data['proposals']
    ids = [p['id'] for p in proposals]
    require(ids and all(type(i) is int for i in ids) and len(ids) == len(set(ids)),
            'expected nonempty proposals with unique integer ids')
    translations = []
    for p in sorted(proposals, key=lambda p: p['id']):
        src = tuple(map(rational, p['source']))
        dst = tuple(map(rational, p['target']))
        require(len(src) == len(dst) == 3, 'expected 3D source and target')
        translations.append(tuple(t - sum(c*x for c, x in zip(row, src))
                                  for t, row in zip(dst, a)))
    scale = lcm(radius.denominator,
                *(x.denominator for v in translations for x in v))
    points = tuple(tuple(x.numerator * (scale // x.denominator) for x in v)
                   for v in translations)
    return Instance(tuple(sorted(ids)), points, scale, int(radius * scale),
                    hashlib.sha256(raw).hexdigest())


def distance2(a, b):
    x, y, z = (a[0]-b[0], a[1]-b[1], a[2]-b[2])
    return x*x + y*y + z*z


def grid_pairs(points, width):
    # Floor works on negative coordinates too. A separation of at most
    # width in each coordinate forces cells equal or adjacent on every axis.
    offsets = tuple(product((-1, 0, 1), repeat=3))
    cells = defaultdict(list)
    for i, (x, y, z) in enumerate(points):
        cx, cy, cz = x // width, y // width, z // width
        for dx, dy, dz in offsets:
            for j in cells.get((cx+dx, cy+dy, cz+dz), ()):
                yield i, j
        cells[cx, cy, cz].append(i)


def sweep_pairs(points, width):
    """Alternative candidate enumeration for the certificate checker."""
    order = sorted(range(len(points)), key=lambda i: points[i][0])
    left = 0
    for right, i in enumerate(order):
        while points[i][0] - points[order[left]][0] > width:
            left += 1
        for k in range(left, right):
            yield i, order[k]


def adjacency(instance, enumerate_pairs):
    points = instance.points
    width = 2 * instance.radius
    limit = width * width
    graph = [0] * len(points)
    bits = [1 << i for i in range(len(points))]
    for i, j in enumerate_pairs(points, width):
        if distance2(points[i], points[j]) <= limit:
            graph[i] |= bits[j]
            graph[j] |= bits[i]
    return graph


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def k_core(graph, mask, k):
    """Peel batches of low-degree vertices in the current induced graph."""
    while mask:
        remove = sum(1 << v for v in vertices(mask)
                     if (graph[v] & mask).bit_count() < k)
        if not remove:
            break
        mask ^= remove
    return mask


def greedy_clique(graph, candidates):
    clique = []
    while candidates:
        v = max(vertices(candidates), key=lambda v: (graph[v] & candidates).bit_count())
        clique.append(v)
        candidates &= graph[v]
    return clique


def greedy_colors(graph, candidates):
    colors = []
    while candidates:
        available = candidates
        color = 0
        while available:
            b = available & -available
            v = b.bit_length() - 1
            color |= b
            candidates ^= b
            available &= ~(b | graph[v])
        colors.append(color)
    return colors


def maximum_clique(graph, labels):
    all_vertices = (1 << len(graph)) - 1
    best = greedy_clique(graph, all_vertices)
    core = k_core(graph, all_vertices, len(best))
    first_vertices = sorted(vertices(core),
                            key=lambda v: (-(graph[v] & core).bit_count(), v))
    # Better incumbents make the certifying core smaller. This deterministic
    # heuristic only chooses a lower bound, never accepts an upper bound.
    for v in first_vertices[:40]:
        choice = [v] + greedy_clique(graph, graph[v] & core)
        if len(choice) > len(best):
            best = choice
    core_degree = len(best)
    core = k_core(graph, core, core_degree)

    # Renumber the certifying core in descending degree order for coloring.
    order = sorted(vertices(core), key=lambda v: (-(graph[v] & core).bit_count(), v))
    bits = {v: 1 << i for i, v in enumerate(order)}
    compact = [sum(bits[v] for v in vertices(graph[u] & core)) for u in order]
    compact_labels = [labels[u] for u in order]
    path = []

    def search(candidates):
        nonlocal best
        if len(path) + candidates.bit_count() <= len(best):
            return None
        colors = greedy_colors(compact, candidates)
        branches = []
        # Process high colors first. When stopping at color i, all remaining
        # vertices are in the first i+1 colors, which bound any extension.
        for i in range(len(colors)-1, -1, -1):
            if len(path) + i + 1 <= len(best):
                break
            for v in vertices(colors[i]):
                path.append(v)
                if len(path) > len(best):
                    best = [order[u] for u in path]
                child = search(candidates & compact[v])
                branches.append([compact_labels[v], child])
                path.pop()
                candidates ^= 1 << v
        remaining_colors = [color & candidates for color in colors]
        # Omit singleton color classes (inferred from uncovered candidates).
        return {
            'branches': branches,
            'colors': [[compact_labels[v] for v in vertices(color)]
                       for color in remaining_colors if color.bit_count() > 1],
        }

    proof = search((1 << len(compact)) - 1)
    return sorted(labels[v] for v in best), {
        'bound': len(best),
        'core_degree': core_degree,
        'core_ids': [labels[v] for v in vertices(core)],
        'proof': proof,
    }


def verify_upper_bound(graph, labels, size, evidence):
    """Check the supplied proof, without using the clique search or coloring."""
    bound, k = evidence['bound'], evidence['core_degree']
    require(type(bound) is int and bound == size, 'upper bound differs from witness')
    require(type(k) is int and 0 <= k <= bound, 'invalid core degree')
    bits = {label: 1 << i for i, label in enumerate(labels)}

    def bit(label):
        require(type(label) is int and label in bits, 'unknown label in proof')
        return bits[label]

    core = 0
    for label in evidence['core_ids']:
        b = bit(label)
        require(not core & b, 'duplicate core id')
        core |= b
    active = (1 << len(graph)) - 1
    while active != core:
        before = active
        for v in vertices(active ^ core):
            if (graph[v] & active).bit_count() < k:
                active ^= 1 << v
        require(active != before, 'could not peel all vertices outside the claimed core')

    def check(candidates, depth, proof):
        require(depth <= bound, 'branch exceeds bound')
        if proof is None:
            require(depth + candidates.bit_count() <= bound, 'invalid cardinality leaf')
            return
        for label, child in proof['branches']:
            b = bit(label)
            require(candidates & b, 'invalid branch vertex')
            candidates ^= b
            check(candidates & graph[b.bit_length()-1], depth + 1, child)
        colors = proof['colors']
        for ids in colors:
            require(len(ids) >= 2, 'invalid nonsingleton color class')
            color = 0
            for label in ids:
                b = bit(label)
                require(candidates & b, 'color class has a repeated or unavailable vertex')
                require(not graph[b.bit_length()-1] & color, 'color class contains an edge')
                candidates ^= b
                color |= b
        require(depth + len(colors) + candidates.bit_count() <= bound,
                'coloring does not prove the claimed bound')

    check(core, 0, evidence['proof'])


def clique_statistics(instance, ids):
    positions = dict(zip(instance.ids, instance.points))
    require(ids and all(type(i) is int and i in positions for i in ids)
            and len(ids) == len(set(ids)), 'invalid clique witness labels')
    selected = [positions[i] for i in ids]
    diameter2 = (2 * instance.radius)**2
    require(all(distance2(p, q) <= diameter2 for p, q in combinations(selected, 2)),
            'clique witness contains a nonedge')
    k = len(selected)
    totals = tuple(map(sum, zip(*selected)))
    mean = [str(Fraction(s, instance.scale * k)) for s in totals]
    # Compare in units of 1/(scale*k) so the rational mean is exact.
    limit = (k * instance.radius)**2
    count = sum(distance2((k*x, k*y, k*z), totals) <= limit
                for x, y, z in instance.points)
    return mean, count


def metadata(dataset, instance, graph):
    return {
        'id': dataset,
        'data_sha256': instance.sha256,
        'n': len(instance.ids),
        'edges': sum(neighbors.bit_count() for neighbors in graph) // 2,
        'radius': str(Fraction(instance.radius, instance.scale)),
    }


def solve(dataset, instance):
    graph = adjacency(instance, grid_pairs)
    ids, evidence = maximum_clique(graph, instance.ids)
    mean, count = clique_statistics(instance, ids)
    verify_upper_bound(graph, instance.ids, len(ids), evidence)
    return {
        **metadata(dataset, instance, graph),
        'clique_size': len(ids),
        'ids': ids,
        'mean_translation': mean,
        'mean_count': count,
        'upper_bound_evidence': evidence,
    }


def verify(dataset, instance, report):
    graph = adjacency(instance, sweep_pairs)
    for key, value in metadata(dataset, instance, graph).items():
        require(type(report[key]) is type(value) and report[key] == value,
                f'metadata mismatch: {key}')
    ids = report['ids']
    mean, count = clique_statistics(instance, ids)
    for key, value in (('clique_size', len(ids)), ('mean_translation', mean),
                       ('mean_count', count)):
        require(type(report[key]) is type(value) and report[key] == value,
                f'witness mismatch: {key}')
    verify_upper_bound(graph, instance.ids, len(ids), report['upper_bound_evidence'])


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('input_dir', type=Path)
    parser.add_argument('--verify', type=Path, metavar='REPORT')
    args = parser.parse_args()
    manifest = load_json((args.input_dir / 'manifest.json').read_bytes())
    datasets = [entry['id'] for entry in manifest]
    require(len(datasets) == len(set(datasets)), 'duplicate manifest id')
    if args.verify:
        reports = load_json(args.verify.read_bytes())
        require([r['id'] for r in reports] == datasets, 'report does not match manifest')
        for dataset, report in zip(datasets, reports):
            verify(dataset, load_instance(args.input_dir / f'{dataset}.json'), report)
        print(f'Verified {len(datasets)} clique witnesses, mean counts and upper bounds.')
    else:
        reports = [solve(dataset, load_instance(args.input_dir / f'{dataset}.json'))
                   for dataset in datasets]
        print('[\n' + ',\n'.join('  ' + json.dumps(r, separators=(',', ':')) for r in reports)
              + '\n]')


if __name__ == '__main__':
    main()
