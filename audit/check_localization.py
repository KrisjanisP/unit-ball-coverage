#!/usr/bin/env python3
"""Independently check the seven pinned registration localization results.

Usage: python3 -B audit/check_localization.py INPUT_DIR

The producer scripts are hashed, not imported or run. The existing independent
box verifier is used for joint depth bounds, not for votes, triples or windows.
"""

import argparse
from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import lcm
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "benchmarks/registration"
if not __package__:
    sys.path.insert(0, str(ROOT))


CASES = ("studyroom", "hotel", "loop-closure", "gazebo", "forest", "low-overlap", "resso")
DELTA = Fraction(1, 100_000_000)
NEIGHBORS = tuple(product((-1, 0, 1), repeat=3))


def require(condition, context):
    if not condition:
        raise ValueError(context)


def same(actual, expected, context):
    require(type(actual) is type(expected), f"{context}: wrong type")
    if type(expected) is dict:
        require(actual.keys() == expected.keys(),
                f"{context}: unexpected or missing fields {actual.keys() ^ expected.keys()}")
        for key in expected:
            same(actual[key], expected[key], f"{context}.{key}")
    elif type(expected) is list:
        require(len(actual) == len(expected), f"{context}: wrong length")
        for i, (a, b) in enumerate(zip(actual, expected)):
            same(a, b, f"{context}[{i}]")
    else:
        require(actual == expected, f"{context}: {actual!r} != {expected!r}")


def distinct_object(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate JSON object key")
    return result


def reject_nonfinite(token):
    raise ValueError(f"nonfinite JSON number: {token}")


def decode(raw):
    return json.loads(raw, parse_float=Fraction, parse_constant=reject_nonfinite,
                      object_pairs_hook=distinct_object)


def digest(raw):
    return sha256(raw).hexdigest()


def compact_digest(value):
    return digest(json.dumps(value, separators=(",", ":")).encode("ascii"))


def pinned_inputs(input_dir, pin_path):
    names = {"manifest.json", *(f"{case}.json" for case in CASES)}
    pins = {}
    for line in pin_path.read_text(encoding="ascii").splitlines():
        fields = line.split()
        require(len(fields) == 2, f"invalid pin: {line!r}")
        checksum, name = fields
        require(re.fullmatch(r"[a-f0-9]{64}", checksum)
                and name in names and name not in pins, f"invalid pin: {line!r}")
        pins[name] = checksum
    same(set(pins), names, "input pin coverage")
    same({path.name for path in input_dir.glob("*.json")}, names, "input export coverage")
    raw = {name: (input_dir / name).read_bytes() for name in pins}
    for name in pins:
        same(digest(raw[name]), pins[name], f"{name} input SHA-256")
    return raw, pins


def number(x):
    require(type(x) in (int, Fraction), "expected an exact JSON number")
    return Fraction(x)


def vector(seq, length):
    require(type(seq) is list and len(seq) == length, f"expected {length} coordinates")
    return tuple(map(number, seq))


def translation(seq):
    require(type(seq) is list and len(seq) == 3 and all(type(x) is str for x in seq),
            "expected three rational translation strings")
    result = tuple(map(Fraction, seq))
    same(seq, list(map(str, result)), "canonical translation strings")
    return result


def integer(x):
    require(x.denominator == 1, "nonintegral scaled coordinate")
    return x.numerator


def geometry(data, meta):
    references = [row for row in data["sets"] if row["id"] == "reference"]
    require(len(references) == 1, "each export must have one reference set")
    reference = references[0]
    pose = vector(reference["pose"], 16)
    require(pose[12:] == (0, 0, 0, 1), "expected an affine row-major reference transform")
    rows = (pose[0:3], pose[4:7], pose[8:11])
    supplied = pose[3:12:4]
    r = number(data["evidence"]["diagnosticTolerance"])
    require(r >= DELTA, "negative contracted radius")
    same(number(meta["voxelSize"]), r, "manifest voxelSize")
    same(number(meta["epsilon"]), 2*r, "manifest epsilon")

    proposals = data["proposals"]
    require(type(proposals) is list and proposals, "expected a nonempty proposal array")
    labels, votes = [], []
    for proposal in proposals:
        label = proposal["id"]
        require(type(label) is int, "expected integer proposal label")
        labels.append(label)
        p, q = (vector(proposal[key], 3) for key in ("source", "target"))
        votes.append(tuple(qj - sum(a*x for a, x in zip(row, p))
                           for row, qj in zip(rows, q)))
    require(len(set(labels)) == len(labels), "duplicate proposal label")
    ref = reference["indices"]
    require(type(ref) is list and all(type(label) is int for label in ref)
            and len(set(ref)) == len(ref) and set(ref) <= set(labels), "invalid reference labels")
    scale = lcm(r.denominator, DELTA.denominator,
                *(x.denominator for point in votes for x in point))
    points = tuple(tuple(integer(x*scale) for x in point) for point in votes)
    return labels, points, scale, r, supplied, sorted(ref)


def hits(points, labels, scale, centre, radii):
    """Score each proposal row at each exact radius, with closed boundaries."""
    scaled = tuple(x*scale for x in centre)
    k = lcm(*(x.denominator for x in scaled))
    cx, cy, cz = (integer(x*k) for x in scaled)
    distances = [(k*x-cx)**2 + (k*y-cy)**2 + (k*z-cz)**2 for x, y, z in points]
    return [sorted(label for label, d2 in zip(labels, distances) if d2 <= limit)
            for limit in ((k*r)**2 for r in radii)]


def graph(points, diameter):
    """Orient edges by record index; only nearby spatial bins can meet."""
    width = max(diameter, 1)
    limit = diameter**2
    bins = defaultdict(list)
    forward = [{} for _ in points]
    for i, (x, y, z) in enumerate(points):
        cx, cy, cz = x // width, y // width, z // width
        for dx, dy, dz in NEIGHBORS:
            for j in bins.get((cx+dx, cy+dy, cz+dz), ()):
                a, b, c = points[j]
                u, v, w = x-a, y-b, z-c
                d2 = u*u + v*v + w*w
                if d2 <= limit:
                    forward[j][i] = (u, v, w, d2)
        bins[cx, cy, cz].append(i)
    return forward


def enclosing_radius_terms(u, v, uv2):
    """Return numerator and denominator of the least squared radius."""
    ux, uy, uz, u2 = u
    vx, vy, vz, v2 = v
    dot = ux*vx + uy*vy + uz*vz
    # The vertex inner products are u.v, u2-u.v, v2-u.v. At a
    # nonacute vertex (including degeneracy), the opposite side is a diameter.
    if dot <= 0:
        return uv2, 4
    if dot >= u2:
        return v2, 4
    if dot >= v2:
        return u2, 4
    # Acute: R^2 = (|u|^2 |v|^2 |u-v|^2) / (4 |u x v|^2).
    x, y, z = uy*vz-uz*vy, uz*vx-ux*vz, ux*vy-uy*vx
    return u2*v2*uv2, 4*(x*x + y*y + z*z)


def triple_counts(points, labels, radius, delta):
    require(radius >= delta >= 0, "negative radius or radius margin")
    lo, mid, hi = ((radius+d)**2 for d in (-delta, 0, delta))
    lim = 4*mid
    forward = graph(points, 2*(radius+delta))
    nominal = []
    stable = True
    triangles = small = central = large = 0
    for i, adj in enumerate(forward):
        for j, u in adj.items():
            at_mid = u[3] <= lim
            if at_mid:
                a, b = labels[i], labels[j]
                nominal.append((min(a, b), max(a, b)))
            if u[3] > 4*lo:
                stable = False
            next_adj = forward[j]
            for k in adj.keys() & next_adj.keys():
                v, w2 = adj[k], next_adj[k][3]
                triangles += at_mid and v[3] <= lim and w2 <= lim
                num, den = enclosing_radius_terms(u, v, w2)
                small += num <= lo*den
                central += num <= mid*den
                large += num <= hi*den
    edge_digest = digest("".join(f"{a} {b}\n" for a, b in sorted(nominal)).encode("ascii"))
    return (dict(edges=len(nominal), triangles=triangles, Q3_minus=small,
                 Q3=central, Q3_plus=large), stable, edge_digest)


def window_groups(points, radius):
    """Build the x/y/z tree by unsorted minima; leaves hold record indices."""
    require(radius >= 0, "negative window radius")
    gaps = [None, None]

    def split(records, axis):
        if axis == 3:
            return records
        buckets = defaultdict(list)
        for i in records:
            buckets[points[i][axis]].append(i)
        children = []
        while buckets:
            anchor = min(buckets)
            cut, end = anchor+2*radius, anchor+4*radius
            window, keep = [], {}
            for x, group in buckets.items():
                if x <= end:
                    window.extend(group)
                if x > cut:
                    keep[x] = group
                # The gap comparison includes the whole active suffix, even
                # points not emitted in this window or not removed afterward.
                for j, threshold in enumerate((cut, end)):
                    dist = abs(x-threshold)
                    if gaps[j] is None or dist < gaps[j]:
                        gaps[j] = dist
            children.append(split(window, axis+1))
            buckets = keep
        return children

    return split(range(len(points)), 0), gaps


def window_counts(points, labels, radius, scale, joint):
    groups, gaps = window_groups(points, radius)
    witness = set(joint)
    sizes, matches = [], 0
    occurrences, record_occurrences = Counter(), Counter()

    def leaf(indices):
        nonlocal matches
        subset = sorted({labels[i] for i in indices})
        sizes.append(len(indices))
        matches += witness.issubset(subset)
        occurrences.update(subset)
        record_occurrences.update(indices)
        return subset

    tree = [[[leaf(indices) for indices in y] for y in x] for x in groups]
    require(len(record_occurrences) == len(points)
            and max(record_occurrences.values(), default=0) <= 8,
            "window coverage or record multiplicity failure")
    require(not witness or matches > 0, "joint witness is absent from the window tree")
    return {
        "leaves": len(sizes),
        "total_leaf_records": sum(sizes),
        "max_size": max(sizes, default=0),
        "H": sum(n**3 for n in sizes),
        "N_cubed": len(points)**3,
        "max_label_multiplicity": max(occurrences.values(), default=0),
        "leaves_containing_reported_joint_witness": matches,
        "min_threshold_gap": {key: None if gap is None else str(Fraction(gap, scale))
                              for key, gap in zip(("2r", "4r"), gaps)},
        "ordered_tree_sha256": compact_digest(tree),
    }


def case_audit(case, meta, raw, checksum, depth, clique, verify, robust):
    labels, points, scale, r, supplied, ref = geometry(decode(raw), meta)
    R, D = integer(r*scale), integer(DELTA*scale)
    radii = (R-D, R, R+D)
    common = dict(id=case, n=len(points), data_sha256=checksum, radius=str(r))
    for name, row in (("depth", depth), ("clique", clique), ("verify", verify),
                      ("robustness", robust)):
        for key, value in common.items():
            if name != "verify" or key != "radius":
                same(row[key], value, f"{name}.{key}")

    supplied_sets = hits(points, labels, scale, supplied, radii)
    supplied_ids = supplied_sets[1]
    same(sorted(set(supplied_ids)), ref, "reference labels")
    same(supplied_sets, [supplied_ids]*3, "supplied label margin")
    same(depth["supplied_translation"], list(map(str, supplied)), "depth.supplied_translation")
    same(depth["supplied_covered_ids"], supplied_ids, "depth.supplied_covered_ids")
    same(depth["reference_ids_match"], True, "depth.reference_ids_match")
    same(robust["supplied_ids_sha256"], compact_digest(supplied_ids), "robustness.supplied_ids_sha256")
    same(robust["supplied_label_set_stable"], True, "robustness.supplied_label_set_stable")

    witness = translation(depth["witness_translation"])
    witness_sets = hits(points, labels, scale, witness, radii)
    ids = witness_sets[1]
    bound = len(ids)
    require(ids and bound >= len(supplied_ids), "empty or inferior joint witness")
    same(witness_sets, [ids]*3, "joint witness label margin")
    same(depth["witness_covered_ids"], ids, "depth.witness_covered_ids")
    same(robust["depth_witness_ids_sha256"], compact_digest(ids), "robustness.depth_witness_ids_sha256")
    for name, row in (("depth", depth), ("verify", verify), ("robustness", robust)):
        same(row["maximum_depth"], bound, f"{name}.maximum_depth")
        same(row["supplied_count"], len(supplied_ids), f"{name}.supplied_count")
    same(depth["upper_bound_replay"]["max_terminal_upper_bound"], bound, "depth terminal bound")
    same(depth["upper_bound_replay"]["unsettled_boxes"], 0, "depth unsettled boxes")

    # Load the independent certifier only after audit() has checked bindings.
    from benchmarks.registration.verify import Registration, certify_depth_bound

    nominal = Registration(points, scale, R, supplied, tuple(ref), checksum)
    same(verify["depth_certificate"], certify_depth_bound(nominal, bound), "verify.depth_certificate")
    expanded = replace(nominal, radius=R+D)
    same(robust["expanded_depth_bound"],
         certify_depth_bound(expanded, bound)["max_terminal_upper_bound"], "robustness expanded bound")
    same(robust["expanded_depth_replay"]["radius"], str(r+DELTA), "robustness expanded radius")

    triples, stable, edge_digest = triple_counts(points, labels, R, D)
    for name, row in (("clique", clique), ("verify", verify), ("robustness", robust)):
        same(row["edges"], triples["edges"], f"{name}.edges")
    require(stable, "the diameter graph changes over the radius margin")
    same(robust["graph_edges_identical"], stable, "robustness.graph_edges_identical")
    same(robust["edges_sha256"], edge_digest, "robustness.edges_sha256")
    require(triples["Q3_minus"] == triples["Q3"] == triples["Q3_plus"],
            "the family of coverable triples changes over the radius margin")
    windows = window_counts(points, labels, R, scale, ids)
    for key, gap in windows["min_threshold_gap"].items():
        require(gap is not None and Fraction(gap) > 2*DELTA, f"insufficient window gap for {key}")
    return {**common, "maximum_depth": bound, **triples, **windows}


def audit(input_dir, scripts=SCRIPTS):
    inputs, pins = pinned_inputs(input_dir, scripts / "inputs.sha256")
    manifest_hash = pins["manifest.json"]
    manifest = decode(inputs["manifest.json"])
    names = ("localization", "depth", "clique", "verify", "robustness")
    script_hash = {name: digest((scripts / f"{name}.py").read_bytes()) for name in names}
    report_bytes = {name: (scripts / "results" / f"{name}.json").read_bytes() for name in names}
    reports = {name: decode(raw) for name, raw in report_bytes.items()}
    bound_reports = {name: digest(report_bytes[name]) for name in ("depth", "clique")}
    loc, depth, clique, verify, robust = (reports[name] for name in names)
    loc_meta = {
        "script_sha256": script_hash["localization"],
        "depth_script_sha256": script_hash["depth"],
        "depth_report_sha256": bound_reports["depth"],
        "manifest_sha256": manifest_hash,
        "delta": str(DELTA),
    }
    same({key: value for key, value in loc.items() if key != "cases"}, loc_meta,
         "localization provenance")
    same(depth["script_sha256"], script_hash["depth"], "depth script binding")
    for name, report in (("depth", depth), ("verify", verify), ("robustness", robust)):
        same(report["manifest_sha256"], manifest_hash, f"{name} manifest binding")
    same(verify["status"], "verified", "verify status")
    same(verify["script_sha256"], {f"{k}.py": script_hash[k] for k in ("depth", "clique", "verify")},
         "verify script bindings")
    same(verify["report_sha256"], bound_reports, "verify report bindings")
    same(robust["script_sha256"], script_hash["robustness"], "robustness script binding")
    for name in bound_reports:
        same(robust[f"{name}_script_sha256"], script_hash[name], f"robustness {name} script binding")
        same(robust[f"{name}_report_sha256"], bound_reports[name], f"robustness {name} report binding")
    same(robust["delta"], str(DELTA), "robustness delta")
    same(robust["failed_margins"], [], "robustness failed margins")
    same(robust["label_hash_encoding"], "compact JSON array of labels in ascending order",
         "robustness label digest encoding")
    same(robust["edge_hash_encoding"],
         "ASCII 'smaller-label larger-label\\n', lexicographic numeric order",
         "robustness edge digest encoding")

    sources = (manifest, loc["cases"], depth["cases"], clique, verify["cases"], robust["cases"])
    for name, rows in zip(("manifest", *names), sources):
        require(type(rows) is list, f"{name} cases must be an array")
        same([row["id"] for row in rows], list(CASES), f"{name} case ids/order")
    outcomes = []
    for case, (meta, reported, *bound) in zip(CASES, zip(*sources)):
        try:
            name = f"{case}.json"
            computed = case_audit(case, meta, inputs[name], pins[name], *bound)
            same(reported, computed, "localization row")
            outcomes.append(computed)
        except (ValueError, TypeError, KeyError, ArithmeticError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
    return {"status": "verified", "localization_sha256": digest(report_bytes["localization"]),
            "delta": str(DELTA), "cases": outcomes}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path, help="directory with the eight pinned JSON files")
    args = parser.parse_args(argv)
    try:
        result = audit(args.input_dir)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        parser.exit(1, f"localization verification failed: {exc}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
