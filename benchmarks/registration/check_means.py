#!/usr/bin/env python3
"""Independently check the all-ties report for the seven registration cases.

Usage: python3 -B check_means.py INPUT_DIR CLIQUE_JSON MEANS_JSON
"""

import argparse
import json
import math
import sys
from collections import Counter, deque
from dataclasses import replace
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import verify


DELTA = Fraction(1, 100_000_000)


def clique_leaves(graph, candidates, k):
    if k == 0:
        yield ()
        return
    candidates = set(candidates)
    if len(candidates) < k:
        return
    degree = {i: len(graph[i] & candidates) for i in candidates}
    stack = [((), candidates, degree, k)]

    while stack:
        chosen, active, degree, needed = stack.pop()
        if needed == 0:
            yield tuple(sorted(chosen))
            continue
        # All active vertices are adjacent to every chosen vertex. A vertex
        # with fewer than needed - 1 active neighbors cannot be in an
        # extension, but its deletion does not rule out other extensions.
        threshold = needed - 1

        def remove(i):
            active.remove(i)
            del degree[i]
            for j in graph[i] & active:
                degree[j] -= 1
                if degree[j] == threshold - 1:
                    yield j

        # Follow the exclusion branch in place. The inclusion branch gets
        # its own candidate set and degrees.
        pending = deque(i for i in active if degree[i] < threshold)
        while len(active) >= needed:
            while pending and len(active) >= needed:
                pending.extend(remove(pending.popleft()))
            if len(active) < needed:
                break

            pivot = min(active, key=lambda i: (degree[i], i))
            if degree[pivot] == len(active) - 1:
                for tail in combinations(sorted(active), needed):
                    yield tuple(sorted(chosen + tail))
                break

            # Including pivot restricts every other selected vertex to its
            # neighborhood. Excluding it keeps every other active vertex.
            included = graph[pivot] & active
            pending.extend(remove(pivot))
            outside = active - included
            if len(outside) < len(included):
                included_degree = {i: degree[i] - len(graph[i] & outside)
                                   for i in included}
            else:
                included_degree = {i: len(graph[i] & included) for i in included}
            stack.append((chosen + (pivot,), included, included_degree, needed - 1))


def enumerate_cliques(graph, candidates, k):
    """Return all distinct k-cliques of the induced graph in label order."""
    maxima = sorted(clique_leaves(graph, candidates, k))
    verify.require(len(maxima) == len(set(maxima)), "duplicate enumerated clique")
    return maxima


def rescale_for_delta(instance):
    scale = math.lcm(instance.scale, DELTA.denominator)
    factor = scale // instance.scale
    step = DELTA.numerator * (scale // DELTA.denominator)
    if factor != 1:
        instance = replace(instance, scale=scale, radius=factor * instance.radius,
                           points=tuple((factor*x, factor*y, factor*z)
                                        for x, y, z in instance.points))
    verify.require(instance.radius > 2 * step, "radius is not greater than 2 delta")
    return instance, step


def stable_graph(instance, step):
    inner = verify.distance_graph(replace(instance, radius=instance.radius - step))
    outer = verify.distance_graph(replace(instance, radius=instance.radius + step))
    verify.require(inner == outer, "labelled graphs differ at 2(r ± delta)")
    # The unperturbed graph is between these two graphs by edge inclusion.
    return inner


def score_mean(instance, step, ids):
    k = len(ids)
    a, b, c = map(sum, zip(*(instance.points[i] for i in ids)))
    inner_limit = (k * (instance.radius - 2*step))**2
    outer_limit = (k * (instance.radius + 2*step))**2
    inner, outer = [], []
    # Distances in units of 1/(scale*k) are exact integers, even when the
    # mean does not lie on the input lattice. Scan all votes, not just ids.
    for i, (x, y, z) in enumerate(instance.points):
        dx, dy, dz = k*x - a, k*y - b, k*z - c
        distance = dx*dx + dy*dy + dz*dz
        if distance <= inner_limit:
            inner.append(i)
        if distance <= outer_limit:
            outer.append(i)
    verify.require(inner == outer, f"labelled hits differ at r ± 2 delta for clique {ids}")
    # The hit set at the nominal radius is between inner and outer.
    return {
        "ids": list(ids),
        "mean_translation": [str(Fraction(t, instance.scale * k)) for t in (a, b, c)],
        "covered_ids": inner,
    }


def check_case(input_dir, case, meta, clique):
    instance = verify.registration(input_dir / f"{case}.json", meta)
    radius = Fraction(instance.radius, instance.scale)
    n = len(instance.points)
    verify.match(clique, "data_sha256", instance.sha256)
    verify.match(clique, "n", n)
    verify.require(verify.reported_number(clique["radius"]) == radius,
                   "clique report radius mismatch")
    verify.verify_clique(instance, clique)

    instance, step = rescale_for_delta(instance)
    graph = stable_graph(instance, step)
    ids = enumerate_cliques(graph, range(n), clique["clique_size"])
    verify.require(tuple(sorted(clique["ids"])) in ids, "certified witness missing")
    maxima = [score_mean(instance, step, clique_ids) for clique_ids in ids]
    histogram = sorted(Counter(len(row["covered_ids"]) for row in maxima).items())
    return {
        "id": case,
        "data_sha256": instance.sha256,
        "n": n,
        "radius": str(radius),
        "clique_size": clique["clique_size"],
        "number_of_maxima": len(maxima),
        "min_mean_count": histogram[0][0],
        "max_mean_count": histogram[-1][0],
        "histogram": [list(pair) for pair in histogram],
        "maxima": maxima,
    }


def expected_report(input_dir, clique_path, scripts):
    manifest, manifest_sha = verify.load_json(input_dir / "manifest.json")
    clique_rows, clique_sha = verify.load_json(clique_path)
    verify.require(tuple(row["id"] for row in verify.array(manifest)) == verify.CASES,
                   "manifest case ids or order mismatch")
    verify.require(tuple(row["id"] for row in verify.array(clique_rows)) == verify.CASES,
                   "clique report case ids or order mismatch")
    rows = []
    for case, meta, clique in zip(verify.CASES, manifest, clique_rows):
        try:
            rows.append(check_case(input_dir, case, meta, clique))
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
    return {
        "script_sha256": scripts["means.py"],
        "clique_script_sha256": scripts["clique.py"],
        "manifest_sha256": manifest_sha,
        "clique_report_sha256": clique_sha,
        "delta": str(DELTA),
        "cases": rows,
    }


def require_exact(actual, expected, path="$"):
    """Compare every field, including types and the order of every array."""
    verify.require(type(actual) is type(expected), f"{path}: type mismatch")
    if type(expected) is dict:
        verify.require(actual.keys() == expected.keys(), f"{path}: object fields mismatch")
        for key in expected:
            require_exact(actual[key], expected[key], f"{path}.{key}")
    elif type(expected) is list:
        verify.require(len(actual) == len(expected), f"{path}: array length mismatch")
        for i, (item, expected_item) in enumerate(zip(actual, expected)):
            require_exact(item, expected_item, f"{path}[{i}]")
    else:
        verify.require(actual == expected, f"{path}: value mismatch")


def script_hashes():
    return {name: verify.digest(Path(__file__).with_name(name).read_bytes())
            for name in ("check_means.py", "verify.py", "clique.py", "means.py")}


def check_means(input_dir, clique_path, means_path):
    supplied, means_sha = verify.load_json(means_path)
    scripts = script_hashes()
    expected = expected_report(input_dir, clique_path, scripts)
    require_exact(supplied, expected)
    return {
        "status": "verified",
        "manifest_sha256": expected["manifest_sha256"],
        "report_sha256": {"clique": expected["clique_report_sha256"], "means": means_sha},
        "script_sha256": scripts,
        "delta": expected["delta"],
        "cases": [{key: value for key, value in row.items() if key != "maxima"}
                  for row in expected["cases"]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("clique_json", type=Path)
    parser.add_argument("means_json", type=Path)
    args = parser.parse_args()
    try:
        result = check_means(args.input_dir, args.clique_json, args.means_json)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
