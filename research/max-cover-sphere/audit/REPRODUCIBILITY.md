# Code reproducibility companion

This is the test record for *Placing a unit ball to cover the most points in fixed dimension*. Run all eight checks from the [code repository](https://github.com/KrisjanisP/unit-ball-coverage) root with `python3 -B run_geometry_audits.py`, or from the extracted manuscript source bundle with `python3 -B paper/fixed-dimension/review_bundle.py --verify`. The scripts below specify every fixture, generation order, mask and split schedule.

## Calling the planar reference

From the directory containing `src/`, run this with `PYTHONPATH=src python3 -B`.
The upper circle touches the lower one only at \((0,1)\). Forcing a split
with the lower circle exercises the parent edge sweep:

```python
from cutting_column_exact import Circle, member_sign
from stopped_circle_depth import solve

c, d = Circle(0, 0, 1), Circle(0, 2, 1)  # centre coordinates, squared radius
value, witness, stats = solve([(c, 1, 0), (d, 1, 0)], [(c,)], trace=True)
assert value == 2 and all(member_sign(k, *witness) == 0 for k in (c, d))
assert stats["splits"] == 1
```

Records have nonnegative integer inside and outside weights; centres and
squared radii are rational. An empty schedule `[]` scores the root as one
leaf and needs no split generator. It is an exact reference fallback, not
the cutting construction with the proved quadratic-time bound.

## Independent checks and fixtures

The coverage oracle enumerates affinely independent supports of at most D+1 input points, solves rational Gram systems for circumcentres, discards radii greater than one and counts all records in each closed unit ball. It is independent of the stopped-cell search. The circle-cell oracle enumerates circle extrema and intersections with both cell sides, then probes interior event columns and intervals with exact comparisons. The lens audit enumerates support circumcentres for rational inner and outer radius brackets; agreement certifies the target optimum.

- [Stopped depth](check_stopped_circle_depth.py): four explicit planar fixtures and seven 3D fixtures, six with distinct sites and one with a repeat. Five 3D inputs are fixed; two are generated with seed 20261124 and coordinates in {-3/2, -1, ..., 3/2}. Planar circle batches are explicit; 3D reduction schedules are deterministic. Together: 91 splits, 61 unblocked joins, 74 curved inward walls.
- [Partition](check_stopped_partition.py): 1,266 fibre probes on 14 splits.
- [Cell predicates](check_cutting_cell_predicates.py): 1,414 cases and 14 pair cases in both orders.
- [Level budget](check_cutting_level_budget.py) and [greedy selector](check_cutting_greedy_net.py): proposal checks and explicit Boolean masks, including repeated slots and a geometric rectangle.
- [Full dimensional cap lift](check_fixed_dimension_cap_lift.py): 59 inputs in dimensions 3-6, seed 20261124, using `--mode full`.
- [Affine-hull controls](check_affine_hull_coverage.py): nine inputs.
- [Lens brackets](check_rational_lens_brackets.py): 11 inputs, seven distinct (including the paper's lens example) and four repeated-source controls.

## Proposal limits

At level j the optional checks require every child conflict list to have size at most m/rho^j and the total number of cells at most Gamma rho^(2j). The budget audit proposes the first t conflicts: rho=2, t=2, Gamma=10 gives level counts (1,9,17) for four separated circles. Other fixtures reject conflict count three against two and level count five against four. These test checks, not a fallback. In the theoretical algorithm a bounded-cost failed proposal is abandoned and the proved sampler run once from the root; the failed pass charges only a prefix of allowed level budgets and one bounded final split. General mask enumeration and compression are not integrated into the solver.

The reference code uses rational bisection for interval probes, with no uniform iteration bound; the real RAM instead obtains a midpoint between exact endpoints in a constant number of operations. Neither finite tests nor Python timings establish operation or working-space bounds. Source implementations include [stopped depth](../src/stopped_circle_depth.py), [cell predicates](../src/cutting_cell_predicates.py), [spatial coverage](../src/spatial_unit_coverage.py), and [solver](../solver.py).
