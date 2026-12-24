#!/usr/bin/env python3
"""Enumerate and score every certified maximum-clique mean exactly."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import lcm
from pathlib import Path
import re

import clique


DELTA = Fraction(1, 10**8)


def size_k_cliques(graph, labels, size):
    """Yield each size-k clique as an ascending label tuple exactly once."""
    clique.require(type(size) is int and size >= 0, "invalid target size")
    if size == 0:
        yield ()
        return

    # Every size-k clique survives degree-(k-1) peeling, including ties.
    core = clique.k_core(graph, (1 << len(graph)) - 1, size - 1)
    order = sorted(clique.vertices(core),
                   key=lambda v: (-(graph[v] & core).bit_count(), v))
    bits = {v: 1 << i for i, v in enumerate(order)}
    compact = [sum(bits[v] for v in clique.vertices(graph[u] & core)) for u in order]
    compact_labels = [labels[u] for u in order]

    def branches(candidates, depth):
        if depth + candidates.bit_count() < size:
            return
        colors = clique.greedy_colors(compact, candidates)
        for i in range(len(colors) - 1, -1, -1):
            # The remaining candidates lie in at most i+1 independent sets.
            if depth + i + 1 < size:
                break
            for v in clique.vertices(colors[i]):
                # This branch owns extensions containing v that did not
                # contain an earlier branch vertex at this node.
                candidates ^= 1 << v
                yield v, candidates & compact[v]

    chosen = []
    stack = [branches((1 << len(compact)) - 1, 0)]
    while stack:
        branch = next(stack[-1], None)
        if branch is None:
            stack.pop()
            if chosen:
                chosen.pop()
            continue
        v, candidates = branch
        label = compact_labels[v]
        if len(chosen) + 1 == size:
            yield tuple(sorted([*chosen, label]))
        else:
            chosen.append(label)
            stack.append(branches(candidates, len(chosen)))


def mean_scorer(instance, size):
    """Return a scorer giving the exact mean and the three closed hit sets."""
    clique.require(type(size) is int and size >= 1, "mean requires a nonempty clique")
    scale = lcm(instance.scale, DELTA.denominator)
    factor = scale // instance.scale
    radius = size * instance.radius * factor
    margin = 2 * size * (scale // DELTA.denominator) * DELTA.numerator
    clique.require(radius > margin, "contracted radius must stay positive")
    small, nominal, large = ((radius + offset)**2 for offset in (-margin, 0, margin))

    # Compare using integer units of 1/(scale*size). Use all votes, even
    # vertices outside the peeled core, and keep coincident labels distinct.
    points = dict(zip(instance.ids, instance.points))
    unit = size * factor
    votes = [(label, x*unit, y*unit, z*unit)
             for label, (x, y, z) in sorted(points.items())]

    def score(ids):
        totals = tuple(map(sum, zip(*(points[label] for label in ids))))
        mean = [str(Fraction(total, instance.scale * size)) for total in totals]
        sx, sy, sz = (total * factor for total in totals)
        inner, hit, outer = [], [], []
        for label, x, y, z in votes:
            dx, dy, dz = x - sx, y - sy, z - sz
            squared = dx*dx + dy*dy + dz*dz
            if squared <= large:
                outer.append(label)
                if squared <= nominal:
                    hit.append(label)
                    if squared <= small:
                        inner.append(label)
        return mean, (inner, hit, outer)

    return score


def check_case(dataset, instance, row):
    clique.verify(dataset, instance, row)
    size = row["clique_size"]
    score = mean_scorer(instance, size)
    graph = clique.adjacency(instance, clique.sweep_pairs)
    selected = tuple(sorted(row["ids"]))
    maxima = {}
    counts = Counter()
    for ids in size_k_cliques(graph, instance.ids, size):
        clique.require(ids not in maxima, f"duplicate maximum clique: {ids}")
        mean, (inner, hit, outer) = score(ids)
        clique.require(inner == hit == outer, f"unstable mean labels at r +/- 2*delta: {ids}")
        if ids == selected:
            clique.require(mean == row["mean_translation"] and len(hit) == row["mean_count"],
                           "certified witness mean or count mismatch")
        maxima[ids] = {"ids": list(ids), "mean_translation": mean, "covered_ids": hit}
        counts[len(hit)] += 1
    clique.require(selected in maxima, "missed certified witness")
    return {
        "id": dataset,
        "data_sha256": instance.sha256,
        "n": len(instance.ids),
        "radius": str(Fraction(instance.radius, instance.scale)),
        "clique_size": size,
        "number_of_maxima": len(maxima),
        "min_mean_count": min(counts),
        "max_mean_count": max(counts),
        "histogram": [[count, counts[count]] for count in sorted(counts)],
        "maxima": [maxima[ids] for ids in sorted(maxima)],
    }


def run(input_dir, clique_json):
    manifest_raw = (input_dir / "manifest.json").read_bytes()
    clique_raw = clique_json.read_bytes()
    manifest, rows = map(clique.load_json, (manifest_raw, clique_raw))
    clique.require(isinstance(manifest, list) and manifest, "expected a nonempty manifest list")
    ids = [row["id"] for row in manifest]
    clique.require(all(isinstance(case, str) and re.fullmatch(r"[a-z0-9][a-z0-9-]*", case)
                       for case in ids) and len(ids) == len(set(ids)),
                   "expected distinct manifest case ids")
    clique.require(isinstance(rows, list) and ids == [row["id"] for row in rows],
                   "clique report case ids or order do not match manifest")
    cases = []
    for dataset, row in zip(ids, rows):
        try:
            instance = clique.load_instance(input_dir / f"{dataset}.json")
            cases.append(check_case(dataset, instance, row))
        except (OSError, ValueError, TypeError, KeyError) as exc:
            raise ValueError(f"{dataset}: {exc}") from exc
    return {
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "clique_script_sha256": hashlib.sha256(Path(clique.__file__).read_bytes()).hexdigest(),
        "manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(),
        "clique_report_sha256": hashlib.sha256(clique_raw).hexdigest(),
        "delta": str(DELTA),
        "cases": cases,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("clique_json", type=Path)
    args = parser.parse_args(argv)
    try:
        report = run(args.input_dir, args.clique_json)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
