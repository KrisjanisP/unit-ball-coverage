#!/usr/bin/env python3
"""Replay nine frozen reports for the seven registration benchmarks."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from math import comb
from pathlib import Path
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
DATA_URL = "https://ariarobotics.github.io/mc-vs-mc-registration/data/real-world"
DEPENDENCIES = {
    "depth": (),
    "clique": (),
    "verify": ("depth", "clique"),
    "robustness": ("depth", "clique"),
    "means": ("clique",),
    "check_means": ("clique", "means"),
    "refit": ("means",),
    "check_refit": ("means", "refit"),
    "localization": ("depth",),
}
DELTA = "1/100000000"


def load_pins():
    pins = {}
    for line in (HERE / "inputs.sha256").read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([0-9a-fA-F]{64})  ([a-z0-9][a-z0-9-]*\.json)", line)
        if not match or match[2] in pins:
            raise ValueError(f"invalid or duplicate checksum line: {line!r}")
        pins[match[2]] = match[1].lower()
    if len(pins) != 8 or next(iter(pins)) != "manifest.json":
        raise ValueError("inputs.sha256 must pin manifest.json followed by seven case files")
    return pins


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_hash(name, data, expected):
    observed = digest(data)
    if observed != expected:
        raise ValueError(f"{name}: SHA256 mismatch (expected {expected}, got {observed})")


def validate_inputs(input_dir, fetch):
    if fetch and input_dir.is_relative_to(HERE.parents[1]):
        raise ValueError("--fetch requires an input directory outside the project")

    pins = load_pins()
    missing = []
    manifest = b""
    for name, expected in pins.items():
        path = input_dir / name
        try:
            data = path.read_bytes()
        except FileNotFoundError:
            if path.is_symlink():
                raise ValueError(f"{path}: dangling input symlink")
            missing.append(name)
            continue
        check_hash(path, data, expected)
        if name == "manifest.json":
            manifest = data

    if missing and not fetch:
        raise ValueError(f"missing input files in {input_dir}: {', '.join(missing)}")
    for name in missing:
        remote = name if name == "manifest.json" else f"{Path(name).stem}/study.json"
        with urlopen(f"{DATA_URL}/{remote}", timeout=30) as response:
            data = response.read()
        check_hash(name, data, pins[name])
        input_dir.mkdir(parents=True, exist_ok=True)
        with (input_dir / name).open("xb") as output:
            output.write(data)
        if name == "manifest.json":
            manifest = data

    # Do not let the manifest direct a solver to any unpinned file.
    cases = json.loads(manifest, parse_float=Decimal)
    if (not isinstance(cases, list) or len(cases) != 7
            or {f"{row['id']}.json" for row in cases} != pins.keys() - {"manifest.json"}):
        raise ValueError("manifest case files do not match inputs.sha256")
    return pins, cases


def match_fields(row, expected, location, error="mismatch"):
    for field, value in expected.items():
        # JSON equality here includes nested types: true must not equal 1.
        if field not in row or json.dumps(row[field], sort_keys=True) != json.dumps(value, sort_keys=True):
            raise ValueError(f"{location} {field} {error}")


def check_bindings(stage, report, scripts, hashes, manifest_hash):
    if stage == "clique":
        return  # The clique report is a bare array, bound by its consumers.
    expected = {"manifest_sha256": manifest_hash}
    if stage in ("verify", "check_means"):
        sources = {
            "verify": ("depth", "clique", "verify"),
            "check_means": ("check_means", "verify", "clique", "means"),
        }[stage]
        expected.update(
            status="verified",
            script_sha256={f"{source}.py": scripts[source] for source in sources},
            report_sha256={source: hashes[source] for source in DEPENDENCIES[stage]},
        )
    else:
        expected["script_sha256"] = scripts[stage]
    if stage in ("robustness", "means", "refit", "check_refit", "localization"):
        for source in DEPENDENCIES[stage]:
            field = "report_sha256" if source == "refit" else f"{source}_report_sha256"
            expected[field] = hashes[source]
        sources = {
            "robustness": ("depth", "clique"),
            "means": ("clique",),
            "refit": ("depth",),
            "check_refit": ("verify",),
            "localization": ("depth",),
        }[stage]
        expected.update({f"{source}_script_sha256": scripts[source] for source in sources})
    if stage == "robustness":
        expected.update(
            failed_margins=[],
            orthogonality_frobenius_strict_limit="1/10000000000000",
            polar_vote_displacement_strict_limit="1/100000000000",
            source_norm_strict_limit=100,
        )
    if stage == "check_refit":
        expected["status"] = "verified"
    if stage in ("robustness", "means", "check_means", "refit", "check_refit", "localization"):
        expected["delta"] = DELTA
    match_fields(report, expected, f"{stage}:")


def compare_reports(input_dir, pins, manifest):
    with tempfile.TemporaryDirectory(prefix="registration-replay-") as directory:
        work = Path(directory)
        reports = {stage: work / f"{stage}.json" for stage in DEPENDENCIES}
        scripts = {stage: digest((HERE / f"{stage}.py").read_bytes()) for stage in reports}
        hashes, cases = {}, {}
        for stage, output in reports.items():
            frozen = Path("results") / output.name
            expected = (HERE / frozen).read_bytes()
            command = [sys.executable, "-B", f"{stage}.py", input_dir,
                       *(reports[source] for source in DEPENDENCIES[stage])]
            with output.open("wb") as stream:
                subprocess.run(command, cwd=HERE, stdout=stream, check=True)
            observed = output.read_bytes()
            if observed != expected:
                raise ValueError(f"{stage} report drift: output differs from {frozen}")
            report = json.loads(observed)
            check_bindings(stage, report, scripts, hashes, pins["manifest.json"])
            hashes[stage] = digest(observed)
            cases[stage] = report if stage == "clique" else report["cases"]
        return combine_rows(manifest, pins, cases)


def labels(row, field, n, location):
    values = row[field]
    if (type(values) is not list
            or any(type(value) is not int or not 0 <= value < n for value in values)
            or values != sorted(set(values))):
        raise ValueError(f"{location} {field}: expected distinct labels in ascending order")
    return values


def label_digest(values):
    return digest(json.dumps(values, separators=(",", ":")).encode("ascii"))


def compare_maxima(case, n, size, depth, clique, robust, means, refit):
    maxima, fitted = means["maxima"], refit["maxima"]
    if (type(maxima) is not list or type(fitted) is not list
            or not maxima or len(maxima) != len(fitted)):
        raise ValueError(f"{case}: missing or mismatched mean and refit maxima")

    selected_ids = labels(clique, "ids", n, f"{case}: clique")
    if len(selected_ids) != size:
        raise ValueError(f"{case}: clique_size inconsistent with selected clique labels")

    mean_counts, refit_pairs = Counter(), Counter()
    previous = []
    selected_found = False
    for i, (mean, fit) in enumerate(zip(maxima, fitted)):
        location = f"{case}: maximum {i + 1}"
        ids = labels(mean, "ids", n, f"{location} mean")
        if len(ids) != size or ids <= previous:
            raise ValueError(f"{location} mean clique size or order mismatch")
        previous = ids
        match_fields(fit, {"ids": ids}, f"{location} refit")

        mean_ids = labels(mean, "covered_ids", n, f"{location} mean")
        refit_ids = labels(fit, "covered_ids", n, f"{location} refit")
        members = set(ids)
        mean_pair = (len(members.intersection(mean_ids)), len(mean_ids))
        pair = (len(members.intersection(refit_ids)), len(refit_ids))
        match_fields(fit, {"clique_count": pair[0], "total_count": pair[1]}, f"{location} refit")
        if mean_pair[1] > depth or pair[1] > depth:
            raise ValueError(f"{location} total count exceeds joint depth")
        # A refit can trade total hits for more hits inside this clique.
        if pair < mean_pair:
            raise ValueError(f"{location} refit is lexicographically worse than its mean")

        if ids == selected_ids:
            selected_found = True
            match_fields(mean, {"mean_translation": clique["mean_translation"]},
                         f"{location} selected mean")
            match_fields(clique, {"mean_count": mean_pair[1]}, f"{location} selected clique")
            match_fields(robust, {"clique_mean_ids_sha256": label_digest(mean_ids)},
                         f"{location} selected mean label hash:")
        mean_counts[mean_pair[1]] += 1
        refit_pairs[pair] += 1
    if not selected_found:
        raise ValueError(f"{case}: selected clique absent from mean maxima")

    mean_summary = {
        "number_of_maxima": len(maxima),
        "min_mean_count": min(mean_counts),
        "max_mean_count": max(mean_counts),
        "histogram": [[count, frequency] for count, frequency in sorted(mean_counts.items())],
    }
    refit_summary = {
        "number_of_maxima": len(fitted),
        "min_refit_count": min(total for _, total in refit_pairs),
        "max_refit_count": max(total for _, total in refit_pairs),
        "histogram": [[clique_hits, total, frequency]
                      for (clique_hits, total), frequency in sorted(refit_pairs.items())],
    }
    return mean_summary, refit_summary


def check_localization(case, n, depth, edges, row):
    location = f"{case}: localization"
    match_fields(row, {"maximum_depth": depth, "edges": edges, "N_cubed": n**3}, location)
    stats = {}
    for field in ("triangles", "Q3_minus", "Q3", "Q3_plus", "leaves", "total_leaf_records",
                  "max_size", "H", "max_label_multiplicity",
                  "leaves_containing_reported_joint_witness"):
        value = row.get(field)
        if type(value) is not int:
            raise ValueError(f"{location} {field}: expected an integer")
        stats[field] = value
    q, triangles = stats["Q3"], stats["triangles"]
    if not (stats["Q3_minus"] == q == stats["Q3_plus"]
            and 0 <= q <= triangles <= comb(n, 3) and q >= comb(depth, 3)):
        raise ValueError(f"{location} inconsistent Q3 or triangle counts")

    leaves, total, maximum = (stats[key] for key in ("leaves", "total_leaf_records", "max_size"))
    multiplicity = stats["max_label_multiplicity"]
    joint = stats["leaves_containing_reported_joint_witness"]
    if not 1 <= multiplicity <= min(8, leaves):
        raise ValueError(f"{location} inconsistent max_label_multiplicity")
    if not 1 <= joint <= min(leaves, multiplicity):
        raise ValueError(f"{location} inconsistent leaves_containing_reported_joint_witness")
    if not 1 <= depth <= maximum <= n:
        raise ValueError(f"{location} inconsistent max_size")
    # Every label occurs, at least one attains the multiplicity, and witness labels occur jointly.
    # The weakest lower bound from leaf sizes puts a largest leaf among the joint leaves.
    if not (max(n + multiplicity - 1, n + (joint - 1) * depth) <= total <= n * multiplicity
            and maximum + (joint - 1) * depth + leaves - joint <= total <= leaves * maximum):
        raise ValueError(f"{location} inconsistent total_leaf_records or leaves")
    # Each leaf contributes s^3, which lies between s and maximum^2 * s.
    lower = maximum**3 + total - maximum + (joint - 1) * (depth**3 - depth)
    if not lower <= stats["H"] <= maximum**2 * total:
        raise ValueError(f"{location} inconsistent H")

    gaps = row.get("min_threshold_gap")
    if type(gaps) is not dict or gaps.keys() != {"2r", "4r"}:
        raise ValueError(f"{location} min_threshold_gap: expected 2r and 4r")
    strict_margin = 2 * Fraction(DELTA)
    for threshold, gap in gaps.items():
        message = f"{location} min_threshold_gap {threshold}"
        if type(gap) is not str:
            raise ValueError(f"{message}: expected a rational string")
        try:
            value = Fraction(gap)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{message}: expected a rational string") from exc
        if value <= strict_margin:
            raise ValueError(f"{message}: must be strictly greater than 2delta")
    tree_hash = row.get("ordered_tree_sha256")
    if type(tree_hash) is not str or not re.fullmatch(r"[0-9a-f]{64}", tree_hash):
        raise ValueError(f"{location} ordered_tree_sha256: expected a SHA256 digest")
    return {**stats, "N_cubed": row["N_cubed"], "min_threshold_gap": gaps,
            "ordered_tree_sha256": tree_hash}


def combine_rows(manifest, pins, cases):
    case_ids = [meta["id"] for meta in manifest]
    for stage, rows in cases.items():
        if type(rows) is not list or [row["id"] for row in rows] != case_ids:
            raise ValueError(f"{stage}: case IDs or order do not match manifest")

    combined = []
    for index, meta in enumerate(manifest):
        case = meta["id"]
        rows = {stage: cases[stage][index] for stage in DEPENDENCIES}
        depth, clique, robust = (rows[stage] for stage in ("depth", "clique", "robustness"))
        n, size, edges = depth["n"], clique["clique_size"], clique["edges"]
        if (any(type(value) is not int for value in (n, size, edges))
                or not 1 <= size <= n or not 0 <= edges <= n * (n - 1) // 2):
            raise ValueError(f"{case}: invalid n, clique_size or edges")
        for stage, row in rows.items():
            metadata = {"data_sha256": pins[f"{case}.json"], "n": n}
            if stage != "verify":
                metadata["radius"] = str(Fraction(meta["voxelSize"]))
            if stage not in ("depth", "localization"):
                metadata["clique_size"] = size
            match_fields(row, metadata, f"{case}: {stage}")

        supplied = labels(depth, "supplied_covered_ids", n, f"{case}: depth")
        witness = labels(depth, "witness_covered_ids", n, f"{case}: depth")
        if not len(supplied) <= len(witness) <= size:
            raise ValueError(f"{case}: expected reference count <= joint depth <= clique size")
        counts = {"supplied_count": len(supplied), "maximum_depth": len(witness)}
        match_fields(depth, {**counts, "reference_ids_match": True}, f"{case}: depth")
        match_fields(rows["verify"], {**counts, "edges": edges, "mean_count": clique["mean_count"]},
                     f"{case}: verify")
        match_fields(robust, {
            **counts,
            "edges": edges,
            "clique_mean_count": clique["mean_count"],
            "supplied_ids_sha256": label_digest(supplied),
            "depth_witness_ids_sha256": label_digest(witness),
            "expanded_depth_bound": len(witness),
            "graph_edges_identical": True,
            "supplied_label_set_stable": True,
            "clique_mean_label_set_stable": True,
        }, f"{case}: robustness")

        mean_summary, refit_summary = compare_maxima(
            case, n, size, len(witness), clique, robust, rows["means"], rows["refit"])
        for stage in ("means", "check_means"):
            match_fields(rows[stage], mean_summary, f"{case}: {stage}", "inconsistent with maxima")
        match_fields(rows["refit"], {"number_of_maxima": refit_summary["number_of_maxima"]},
                     f"{case}: refit", "inconsistent with maxima")
        match_fields(rows["check_refit"], refit_summary, f"{case}: check_refit",
                     "inconsistent with maxima")
        localization = check_localization(case, n, len(witness), edges, rows["localization"])
        combined.append({
            **robust,
            **mean_summary,
            "min_refit_count": refit_summary["min_refit_count"],
            "max_refit_count": refit_summary["max_refit_count"],
            "refit_histogram": refit_summary["histogram"],
            "localization": localization,
        })
    return combined


def print_table(report):
    rows = [("case", "n", "r", "reference", "mean total", "refit total",
             "joint depth", "clique size", "losses")]
    cliques = mean_hits = refit_losses = proposals = 0
    for row in report:
        depth, maxima = row["maximum_depth"], row["number_of_maxima"]
        losses = sum(frequency for _, total, frequency in row["refit_histogram"] if total < depth)
        mean_hits += sum(frequency for total, frequency in row["histogram"] if total == depth)
        cliques += maxima
        refit_losses += losses
        proposals += row["n"]
        rows.append(tuple(map(str, (row["id"], row["n"], row["radius"], row["supplied_count"],
                                    f"{row['min_mean_count']}-{row['max_mean_count']}",
                                    f"{row['min_refit_count']}-{row['max_refit_count']}",
                                    depth, row["clique_size"], f"{losses}/{maxima}"))))
    widths = [max(map(len, column)) for column in zip(*rows)]
    for case, *values in rows:
        counts = "  ".join(f"{value:>{width}}" for value, width in zip(values, widths[1:]))
        print(f"{case:<{widths[0]}}  {counts}")
    print(f"Totals: {cliques} maximum cliques; mean-optimal hits {mean_hits}/{cliques}; "
          f"refit losses {refit_losses}/{cliques}; {proposals:,} proposals")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("--fetch", action="store_true",
                        help="retrieve missing pinned JSON files without replacing any files")
    args = parser.parse_args(argv)
    try:
        input_dir = args.input_dir.resolve()
        pins, manifest = validate_inputs(input_dir, args.fetch)
        print_table(compare_reports(input_dir, pins, manifest))
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"replay failed: {exc}\n")


if __name__ == "__main__":
    main()
