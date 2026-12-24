# Covering the most points with a unit ball

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25598883.svg)](https://doi.org/10.5281/zenodo.25598883)
[![ORCID 0009-0008-5713-5914](https://img.shields.io/badge/ORCID-0009--0008--5713--5914-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0008-5713-5914)

Lean 4 proofs, reference code and experiments for

> K. Petručeņa, *On a unit ball placement problem: covering the most points in fixed dimension*, [arXiv:2611.41110](https://arxiv.org/abs/2611.41110).

Given $N$ points in $\mathbb R^D$, where should we place a closed ball of radius one so that it covers as many of them as possible? For every fixed $D\ge2$ a best position can be found in $O(N^D)$ time and linear space. The model is exact real arithmetic with square roots. Points may repeat and need not be in general position.

The Lean proofs go further than version 1 of the paper. They belong to a revision in preparation.

## What Lean proves

| Problem | Time | Space |
| --- | --- | --- |
| Cover the most points, or the largest total weight, with a unit ball | $O(N^D)$ | $O(N)$ |
| Find a point in the most of $N$ closed balls and closed exteriors with any radii | $O(N^D)$ | $O(N)$ |
| The planar case with $m$ weighted circles, $k$ of them distinct | $O(m\log m+k^2)$ | $O(m)$ |
| Unit balls when only $Q$ of the $D$-subsets fit in a unit ball | $O(N\log N+Q)$ | $O(N)$ |
| Match the most points of two separated clouds in $\mathbb R^3$ by a translation, $n$ points each | $O(n^4)$ | $O(n)$ |

For each row Lean proves that one fixed program for each dimension returns a correct answer within these bounds, for every input. The library also proves

- that a nearest centre to a given point can be found for every number of covered points,
- how many fixed affine functions of the weights are needed to represent the optimum, and
- a linear-time reduction from finding a hyperplane through the most integer points.

The [guide to the proofs](formal/README.md) links each statement to its Lean theorem. It also says what is proved only in part and which definitions a reader should check. All proofs use only Lean's standard axioms.

To check them, install [elan](https://github.com/leanprover/elan) and run

```sh
cd formal
lake exe cache get
python3 -B check.py
```

The verified programs are far too large to run. Bit lengths, rounding and the Python and C++ code below are outside the proofs.

## Try the solver in three dimensions

The [reference solver](src/spatial_unit_coverage.py) takes integers or fractions and computes an exact centre. It needs Python 3.11 or newer and no packages. From the root of the repository:

```sh
PYTHONPATH=src python3 -B - <<'PY'
from spatial_unit_coverage import solve

points = [(-1, 0, 0), (1, 0, 0), (0, 0, 0), (3, 0, 0)]
count, centre, labels = solve(points)
print(count, labels)   # 3 (0, 1, 2)
PY
```

The first two points are exactly two units apart, so only their midpoint covers both. `python3 -B run_geometry_audits.py` runs [14 independent checks](audit/README.md) of the solver and of the geometry in the paper. [`solver.py`](solver.py) is a separate floating-point prototype.

## Aligning point clouds

If the rotation between two scans is known, each proposed match votes for a translation. The largest set of matches that agree is then a ball covering the most votes. [The registration study](benchmarks/registration/README.md) finds these sets exactly on seven public examples. In one of them 52 matches need a shift of 0.13 m and 53 need 27.73 m ([details](benchmarks/registration/nearest/README.md)).

## Contents

| Path | Contents |
| --- | --- |
| [`formal/`](formal/README.md) | Lean proofs, catalogue of results, audit script and its receipt |
| [`src/`](src/) | Exact solver for three dimensions and its geometry |
| [`audit/`](audit/README.md) | Independent checks of the solver, the constructions and the registration results |
| [`benchmarks/registration/`](benchmarks/registration/README.md) | Registration study: programs, results and timing logs |

Releases from 1.1.0 on are archived at [10.5281/zenodo.25598883](https://doi.org/10.5281/zenodo.25598883), which always leads to the latest one. The tag [`v1.0.0`](https://github.com/KrisjanisP/unit-ball-coverage/tree/v1.0.0) is the version cited in arXiv v1 and archived separately as [10.5281/zenodo.24682728](https://doi.org/10.5281/zenodo.24682728). It has an older directory layout and 58 Lean results.

## Use of AI

The Lean proofs, programs and tests were produced with extensive use of AI systems directed by the author. The author is responsible for the content.

## Citation and licence

To cite the software, see [CITATION.cff](CITATION.cff). The code and proofs are available under the [MIT License](LICENSE). The point-cloud data come from [Babanazari and Fathian](https://github.com/ariarobotics/mc-vs-mc-registration). They have their own licence and are not included; a script downloads them.
