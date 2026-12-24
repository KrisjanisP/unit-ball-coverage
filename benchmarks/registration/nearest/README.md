# Nearest translations for every inlier count

How far must the supplied translation move to gain another inlier? For
each of the seven examples these files give the minimum movement for
every attainable count, an independent certificate, and timings of the
search for the maximum count alone.

On KITTI, 52 proposals need 0.131040 m and 53 need 27.732686 m. All
distances refer to the supplied reference matrix. A larger count need not
mean a more accurate pose.

## Check the results

Download the pinned inputs as described [one level up](../README.md). From
the project root:

```sh
export SPHERE_INPUTS="$INPUT_DIR"
python3 -B -m unittest discover -s audit/nearest
python3 -B audit/nearest/check_profile_archive.py --root . "$INPUT_DIR"
python3 -B audit/nearest/check_nearest_trials.py --root . \
  --nearest-dir benchmarks/registration/nearest --rounds 8 \
  "$INPUT_DIR" benchmarks/registration/nearest/results/nearest-2026-12-22.jsonl
```

The first audit checks the movement for every count against its box
certificate. The second checks every timed trial. A third script,
`check_tables.py`, compares the paper's tables with these files. It needs
the LaTeX source and stays with the manuscript.

| File | Contents |
| --- | --- |
| [src/nearest.cpp](src/nearest.cpp) | Solver used in the timings. Its hash is bound to the log; do not edit it. |
| [v2/nearest.cpp](v2/nearest.cpp) | The same search extended to all counts |
| [results/profiles-2026-12-22/](results/profiles-2026-12-22/) | Movements for all counts, from all votes and from the filtered votes, with the box certificates |
| [results/nearest-2026-12-22.jsonl](results/nearest-2026-12-22.jsonl) | 224 timed trials: four variants, seven inputs, eight rounds |
| [results/kitti-sensitivity-2026-12-22.json](results/kitti-sensitivity-2026-12-22.json) | Certified KITTI movements at other tolerances |
| [results/kitti-transfer-2026-12-24.json](results/kitti-transfer-2026-12-24.json) | Comparison with the pose in the upstream benchmark |
| [results/table-check-2026-12-24.json](results/table-check-2026-12-24.json) | Output of the comparison with the paper's tables |
| [pilots/](pilots/) | Drivers that ran the solver and recorded provenance |

## Build

GCC 15.2.0 with `-O3` and GMP 6.3.0 reproduced the timed binaries byte
for byte on 24 December 2026:

```sh
g++ -std=c++17 -O3 src/nearest.cpp -lgmpxx -lgmp -o nearest
```

Other compilers give the same answers but a different binary hash. The
paths recorded in the logs point to a scratch directory that no longer
exists. The recorded hashes identify the files kept here.

## Limits

- The solver tries sets of at most three tight votes and takes
  \(O(N^4)\) arithmetic operations in the worst case. It is separate from
  the cubic cutting algorithm of the paper.
- The certificate can fail on degenerate supports. It succeeded on all
  seven inputs.
- The KITTI jump holds if every vote moves by at most one millimetre. At
  tolerance 0.31 m it disappears.
