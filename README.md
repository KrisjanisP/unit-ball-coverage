# Unit-ball coverage in fixed dimension: reference code and Lean proofs

Companion software for *On a unit ball placement problem: covering the most points in fixed dimension*, by Krišjānis Petručeņa. The problem is to place **one closed unit ball** so that it covers as many input sites as possible. A site exactly one unit from the centre counts.

## Try the 3D reference

From the root of the extracted source, using Python 3.11 or newer (standard library only):

```sh
cd research/max-cover-sphere
PYTHONPATH=src python3 -B - <<'PY'
from spatial_unit_coverage import solve

points = [(-1, 0, 0), (1, 0, 0), (0, 0, 0), (3, 0, 0)]
count, centre, labels = solve(points)
print(count, labels)   # 3 (0, 1, 2)
assert labels == tuple(i for i, p in enumerate(points) if centre.covers(p))
PY
```

The first two sites are exactly two units apart. Their midpoint is the only centre that covers both; it also covers the third site. The [reference solver](research/max-cover-sphere/src/spatial_unit_coverage.py) accepts integers or `fractions.Fraction`, computes an exact centre, and returns indices in the original zero-based order. `solver.py` is a separate floating-point prototype.

## Reproduce the evidence

| Evidence | Where to start |
| --- | --- |
| **14 finite geometry audits.** Run `python3 -B run_geometry_audits.py` at the archive root. Includes coplanar and lower-rank inputs, tangencies, missed-site search, reflected feasibility, singleton-tip transfer controls and the rational lower-bound construction. | [Test record](research/max-cover-sphere/audit/REPRODUCIBILITY.md) |
| **Lean 4 proofs.** The finite planar candidate solver maximises depth for nonnegative weights on closed disks and their closed exteriors. Combined with the 3D reduction it gives an optimal placement, count and labels. | [Catalogue](lean-knowledge/CATALOGUE.md) · [checked examples](research/max-cover-sphere/formal/MaxCover/PlanarSpec.lean) · [verification receipt](research/max-cover-sphere/formal/verification.json) |
| **Algorithmic bounds.** The proof of the quadratic-time, linear-workspace planar cutting algorithm and the fixed-dimensional bounds is in the paper. The Lean solver is a different, direct candidate scan; the Python checks are finite and do not establish asymptotic bounds. | [Implementation notes](research/max-cover-sphere/benchmarks/three_d/IMPLEMENTATION.md) |

To rebuild the formal evidence in a fresh copy, install [elan](https://github.com/leanprover/elan), then run the following **from the archive root**:

```sh
cd research/max-cover-sphere/formal
lake exe cache get
python3 -B check.py
```

Use the committed Lake manifest. A first installation needs network access for the pinned toolchain, dependencies and mathlib cache. The check builds the project and audits the transitive axioms for all **58 catalogued declarations**; it writes fresh receipts. The [proof library guide](lean-knowledge/README.md) explains their scope and fingerprints. No external research dataset is required.

## Citation, license and source provenance

[CITATION.cff](CITATION.cff) identifies the software and author. Cite the **software version** you used, separately from the paper. The companion's release version is independent of the internal Lean package version.

The code and Lean proofs are licensed under the [MIT License](LICENSE). Copyright (c) 2026 Krišjānis Petručeņa.

[EXPORT_FILES.txt](EXPORT_FILES.txt) lists the original sources copied into this distribution. Reader documentation and verification receipts are maintained separately. The maintainer's `python3 -B export_sources.py --check` compares the copy with the original development workspace; it is not needed to run the archive.
