#!/usr/bin/env python3
"""Independently replay the pinned KITTI pose link and two profile witnesses."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path


REG = Path("benchmarks/registration")
PROFILE = REG / "nearest/results/profiles-2026-12-22/profiles.json"
CASE = "loop-closure"
ROW_URL = (
    "https://raw.github.com/HKUST-Aerial-Robotics/LiDAR-Registration-Benchmark/"
    "c0eb68356fdd8e58d7d846f0c1fde592651753be/benchmarks/kitti_lc/test_20_30.txt"
)
ROW_SHA256 = "2f9de9ca4283b3c033ffbd4eab074ad9f13d22c141ca0d8ee5d9cbf742de50ce"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def find_root():
    for start in (Path.cwd(), Path(__file__).resolve().parent):
        for parent in (start, *start.parents):
            for candidate in (parent, parent / "research/max-cover-sphere"):
                if (candidate / REG / "inputs.sha256").is_file():
                    return candidate
    raise ValueError("project not found; supply --root")


def read_pinned(root, directory):
    checked = set()
    parsed = {}
    needed = {"manifest.json", f"{CASE}.json"}
    for line in (root / REG / "inputs.sha256").read_text(encoding="ascii").splitlines():
        digest, name = line.split()
        require(Path(name).name == name and name not in checked, f"invalid pin: {name}")
        data = (directory / name).read_bytes()
        require(sha256(data).hexdigest() == digest, f"export digest mismatch: {name}")
        checked.add(name)
        if name in needed:
            parsed[name] = json.loads(data, parse_float=Fraction)
    require(len(checked) == 8 and parsed.keys() == needed,
            "expected eight export pins including manifest and KITTI")
    return parsed, len(checked)


def benchmark_row(path):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == ROW_SHA256, "benchmark row file digest mismatch")
    lines = data.decode("ascii").splitlines()
    require(lines[0].split()[:4] == ["seq", "i", "seq_db", "j"], "unexpected row header")
    pair = (6, 50, 6, 859)
    matches = [
        (i, fields[4:])
        for i, line in enumerate(lines[1:], 2)
        if tuple(map(int, (fields := line.split())[:4])) == pair
    ]
    require(len(matches) == 1 and matches[0][0] == 850, "pair not unique at physical line 850")
    return tuple(map(Fraction, matches[0][1]))


def split_pose(pose):
    require(len(pose) == 16 and tuple(pose[12:]) == (0, 0, 0, 1),
            "expected a row-major homogeneous pose")
    return tuple(tuple(pose[i:i + 3]) for i in (0, 4, 8)), tuple(pose[i] for i in (3, 7, 11))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def subtract(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def square(v):
    return dot(v, v)


def votes(proposals, matrix):
    out = {}
    for p in proposals:
        label = p["id"]
        require(type(label) is int and label not in out, "invalid or repeated proposal label")
        out[label] = subtract(p["target"], (dot(a, p["source"]) for a in matrix))
    return out


def rational_hits(sites, centre, radius):
    return {i for i, v in sites.items() if square(subtract(v, centre)) <= radius**2}


def exported_hits(hits, labels, expected, name):
    require(len(hits) == len(labels) == expected and hits == set(labels),
            f"{name}: exact labelled inlier set mismatch")


def sign(x):
    return (x > 0) - (x < 0)


def radical_sign(a, b, q):
    """Exact sign of a+b*sqrt(q), taking squares only for opposing terms."""
    if not q or not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a*a - q*b*b)


def strict_bounds(compare, lo, hi, name):
    require(compare(Fraction(lo)) > 0 and compare(Fraction(hi)) < 0,
            f"{name}: outside expected strict interval ({lo}, {hi})")
    return [lo, hi]


def translation_differences(a, b, displacement, norm_gap, name):
    displacement2 = square(subtract(a, b))
    big, small = sorted((square(a), square(b)), reverse=True)

    def compare_norm_gap(t):
        # Compare sqrt(big) to sqrt(small)+t by squaring these nonnegative terms.
        return radical_sign(big - small - t*t, -2*t, small)

    return {
        "euclidean_displacement_m_strict_bounds": strict_bounds(
            lambda t: sign(displacement2 - t*t), *displacement, name + " displacement"),
        "absolute_difference_of_norms_m_strict_bounds": strict_bounds(
            compare_norm_gap, *norm_gap, name + " difference of norms"),
    }


def matrix_max_difference(a, b):
    return max(abs(diff) for row_a, row_b in zip(a, b, strict=True)
               for diff in subtract(row_a, row_b))


def profile_hits(raw, sites, seed, radius, reference_hits):
    profile = json.loads(raw, parse_float=Fraction)
    require(profile["schema"] == 1, "unexpected profile schema")
    cases = [v for v in profile["cases"] if v["id"] == CASE]
    require(len(cases) == 1, "expected one KITTI profile case")
    case = cases[0]
    scale = lcm(radius.denominator, *(v.denominator for v in seed),
                *(v.denominator for site in sites.values() for v in site))
    require(int(case["scale"]) == scale and case["n"] == len(sites)
            and case["seed_count"] == len(reference_hits), "profile input or scale mismatch")
    seed_wire = case["frontier"][0]
    require(seed_wire["count"] == len(reference_hits) and seed_wire["support"] == []
            and seed_wire["centre"] == {"a": [str(int(v*scale)) for v in seed],
                                        "b": ["0", "0", "0"], "d": "1", "q": "0"},
            "profile seed disagrees with exported reference translation")

    result = []
    for expected, overlap, bounds in (
        (52, 37, ("0.131040025", "0.131040026")),
        (53, 0, ("27.732686494", "27.732686495")),
    ):
        records = [row for row in case["frontier"] if row["count"] == expected]
        require(len(records) == 1, f"expected one stored {expected} breakpoint")
        record = records[0]
        wire = record["centre"]
        d, q = int(wire["d"]), int(wire["q"])
        require(d > 0 and q >= 0 and len(wire["a"]) == len(wire["b"]) == 3,
                f"invalid {expected} witness coordinates")
        # The stored centre is in scaled vote coordinates. Decode and score in metres.
        a = tuple(Fraction(int(x), d*scale) for x in wire["a"])
        b = tuple(Fraction(int(x), d*scale) for x in wire["b"])

        def distance_sign(point, cutoff):
            delta = subtract(a, point)
            return radical_sign(square(delta) + q*square(b) - cutoff**2, 2*dot(delta, b), q)

        signs = {i: distance_sign(site, radius) for i, site in sites.items()}
        hits = {i for i, s in signs.items() if s <= 0}
        tight = sorted(i for i, s in signs.items() if s == 0)
        support = record["support"]
        require(len(hits) == expected and len(hits & reference_hits) == overlap,
                f"{expected} witness count or reference overlap mismatch")
        require(0 < len(support) == len(set(support)) <= 3 and set(support) <= set(tight),
                f"{expected} witness support is not exact boundary inliers")
        span = strict_bounds(lambda t: distance_sign(seed, t), *bounds,
                             f"{expected} witness displacement")
        beyond = distance_sign(seed, 2*radius) > 0
        require(beyond == (expected == 53) and (not beyond or Fraction(span[0]) > 2*radius),
                f"{expected} witness: unexpected relation to 2r")
        result.append({"count": len(hits), "reference_overlap": overlap, "tight_labels": tight,
                       "displacement_from_reference_m_strict_bounds": span,
                       "displacement_from_reference_gt_2r": beyond})
    return result


def audit(root, directory, row_file):
    data, pins_checked = read_pinned(root, directory)
    cases = [v for v in data["manifest.json"] if v["id"] == CASE]
    require(len(cases) == 1, "expected one KITTI manifest entry")
    case = cases[0]
    require((case["title"], case["dataset"], case["sourceScan"], case["targetScan"])
            == ("KITTI loop closure \u00b7 06", "kitti-lc", 50, 859), "manifest pair mismatch")
    item = data[f"{CASE}.json"]
    radius = item["evidence"]["diagnosticTolerance"]
    require(radius == Fraction("0.30") == case["voxelSize"] == case["epsilon"]/2,
            "diagnostic tolerance mismatch")
    sets = {entry["id"]: entry for entry in item["sets"]}
    row_a, row_t = split_pose(benchmark_row(row_file))
    ref_a, ref_t = split_pose(sets["reference"]["pose"])
    con_a, con_t = split_pose(sets["consensus"]["pose"])
    row_rotation_max = matrix_max_difference(row_a, ref_a)
    row_translation_max = max(map(abs, subtract(row_t, ref_t)))
    require(row_rotation_max == Fraction("0.0000006448950952")
            and row_translation_max == Fraction("0.0000000010267235"),
            "row-to-export componentwise maxima mismatch")
    consensus_rotation_max = matrix_max_difference(ref_a, con_a)
    require(consensus_rotation_max > 0, "consensus rotation block equals reference")

    proposals = item["proposals"]
    require(len(proposals) == 5604, "unexpected proposal count")
    ref_sites = votes(proposals, ref_a)
    ref_hits = rational_hits(ref_sites, ref_t, radius)
    con_hits = rational_hits(votes(proposals, con_a), con_t, radius)
    row_hits = rational_hits(votes(proposals, row_a), row_t, radius)
    hybrid_hits = rational_hits(ref_sites, con_t, radius)
    exported_hits(ref_hits, sets["reference"]["indices"], 42, "exported reference")
    exported_hits(con_hits, sets["consensus"]["indices"], 54, "exported consensus")
    require(row_hits == ref_hits, "benchmark pose inliers differ from exported reference")
    require(len(hybrid_hits) == 48 and hybrid_hits <= con_hits, "unexpected hybrid inliers")
    profile_raw = (root / PROFILE).read_bytes()
    return {
        "inputs_pins_checked": pins_checked,
        "benchmark": {"url": ROW_URL, "sha256": ROW_SHA256, "physical_line_1based": 850,
                      "sequence": "06", "source_scan": 50, "target_scan": 859},
        "proposal_count": len(proposals),
        "tolerance_m": str(radius),
        "benchmark_vs_exported_reference": {
            "rotation_max_absolute_entry_difference": str(row_rotation_max),
            "translation_max_absolute_entry_difference_m": str(row_translation_max),
            **translation_differences(row_t, ref_t, ("0.0000000011663", "0.0000000011664"),
                                      ("0.0000000002178", "0.0000000002179"), "row vs reference"),
        },
        "consensus_vs_exported_reference": {
            "rotation_max_absolute_entry_difference": str(consensus_rotation_max),
            **translation_differences(con_t, ref_t, ("27.885824396", "27.885824397"),
                                      ("24.656685711", "24.656685712"), "consensus vs reference"),
        },
        "scores": {
            "benchmark_pose": {"count": len(row_hits), "matches_exported_reference_labels": True},
            "reference": {"count": len(ref_hits), "matches_exported_labels": True},
            "consensus": {"count": len(con_hits), "matches_exported_labels": True},
            "reference_matrix_consensus_translation": {"count": len(hybrid_hits),
                                                        "subset_of_consensus_labels": True},
        },
        "profile_sha256": sha256(profile_raw).hexdigest(),
        "profile_witnesses": profile_hits(profile_raw, ref_sites, ref_t, radius, ref_hits),
        "profile_scope": "Scores and displacement bounds at supplied witnesses only; no minimum certified.",
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    cli.add_argument("row_file", type=Path, metavar="ROW_FILE")
    cli.add_argument("--root", type=Path, help="max-cover-sphere project root")
    args = cli.parse_args()
    try:
        report = audit(args.root or find_root(), args.input_dir, args.row_file)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        cli.exit(1, f"audit_link: {exc}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
