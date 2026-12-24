# Independent checks

These scripts test the solver, the constructions in the paper and the registration results on finite inputs. They use only the Python standard library. They are tests: the general statements are proved in the paper and in [Lean](../formal/README.md).

| Scripts | What they check |
| --- | --- |
| `python3 -B run_geometry_audits.py` from the root of the repository | 14 audits of the solver and the geometry, described below. They specify their fixtures, generation order, masks and split schedules. |
| [`check_unpaired.py`](check_unpaired.py), [`check_pair_windows.py`](check_pair_windows.py) | Matching two clouds under translation: the encoding of arbitrary votes and the generation of nearby pairs |
| [`check_joint_budget.py`](check_joint_budget.py) (`arithmetic` or `geometry`) | The grid behind the lower bound for affine scores |
| [`check_sample_drawing.py`](check_sample_drawing.py), [`check_refit_loss.py`](check_refit_loss.py) | One small drawing of a planar cut, and the smallest examples where refitting a clique loses matches |
| `check_localization.py`, `check_paired.py`, `check_threshold.py`, `check_registration_margins.py`, [`nearest/`](nearest/) | The results and timing logs of the [registration study](../benchmarks/registration/README.md) |

## Calling the planar reference

From the root of the repository, run this with `PYTHONPATH=src python3 -B`.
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
squared radii are rational. With an empty schedule `[]`, the root is a
leaf: test the origin, rightmost marks and pair contacts. In a split
instance, a leaf accepts only candidates strictly inside it. An empty
schedule needs no split generator and gives no quadratic-time guarantee.

## Independent checks and fixtures

The coverage oracle enumerates affinely independent supports of at most D+1 input points, solves rational Gram systems for circumcentres, discards radii greater than one and counts all records in each closed unit ball. It is independent of the stopped-cell search. The circle-cell oracle enumerates circle extrema and intersections with both cell sides, then probes interior event columns and intervals with exact comparisons. The lens audit enumerates support circumcentres for rational inner and outer radius brackets; agreement certifies the target optimum.

- [Stopped depth](check_stopped_circle_depth.py): six planar comparisons against the independent oracle and seven 3D fixtures, six with distinct sites and one with a repeat. Additional leaf controls check a tangency away from all three marks, two contacts with the same horizontal coordinate, and strict exclusion on straight and curved sides. Five 3D inputs are fixed; two are generated with seed 20261124 and coordinates in {-3/2, -1, ..., 3/2}. Planar circle batches are explicit; 3D reduction schedules are deterministic. Together: 91 splits, 61 unblocked joins, 74 curved inward walls.
- [Partition](check_stopped_partition.py): 1,266 fibre probes on 14 splits.
- [Cell predicates](check_cutting_cell_predicates.py): 1,414 cases and 14 pair cases in both orders.
- [Level budget](check_cutting_level_budget.py) and [greedy selector](check_cutting_greedy_net.py): proposal checks and explicit Boolean masks, including repeated slots and a geometric rectangle.
- [Trace catalogue](check_cutting_trace_catalogue.py): for prefixes of one six-slot fixture, compare every geometric trace of two continuous query families with the affine-sign enumerator. For six slots the open slabs have 14 masks; the moving query circle has 16, all contained in its 22-mask lift. Equality faces and all 64 slot restrictions are checked. An extra lifted mask is exhibited, not treated as a geometric witness.
- [Paired halving](check_cutting_merge_net.py) compares conditional probabilities against enumeration and tests both fast and general combinatorial paths. The [geometric merge audit](check_cutting_merge_reduce.py) pads 55 distinct rational circles to 64 slots, takes seven tree halves and a final root half, and measures the error on the whole padded list. Its deliberately small capacities test actual compression, not the theorem's asymptotic choice of constants.
- [Full dimensional cap lift](check_fixed_dimension_cap_lift.py): 59 inputs in dimensions 3-6, seed 20261124, using `--mode full`.
- [Affine-hull controls](check_affine_hull_coverage.py): nine inputs test the intrinsic metric and lifted witnesses. A tetrahedron scores three in space and four in each of four exact planar projections, including one with coincident labels.
- [Lens brackets](check_rational_lens_brackets.py): 11 inputs, seven distinct (including the paper's lens example) and four repeated-source controls.
- [3D missed-site search](check_spatial_miss_peeling.py): compares winning counts and returned labels against an all-subset oracle on 21 inputs. Separate controls check the three-site counterexample and a closed circle contact scoring five between gaps scoring three.
- [Reflected feasibility test](check_spatial_reflected_lift.py): compares 18 enclosing balls in four dimensions with independently computed hull projections. Four additional fixtures check the manuscript's squared-radius threshold and the directions it returns.
- [Singleton-tip transfer](check_singleton_tip_transfer.py): nine fixtures and 24 seeded cases check exact witnesses and independent planar maxima for the finite encoding, including repeated tips and negative controls. This is not a general weighted-site search or a complexity-bound implementation.

## Proposal limits

At level j the optional trial requires every child conflict list to have size at most m/rho^j and the total number of cells admitted at that level to be at most Gamma rho^(2j). The budget audit proposes the first t conflicts: rho=2, t=2, Gamma=10 gives level counts (1,9,17) for four separated circles. Other fixtures reject conflict count three against two and level count five against four. The implemented trial checks an entire batch before descent; rejection restarts from the root. Charge work on the rejected batch to its already admitted parent. The paper's theorem uses the deterministic sampler directly.

The default 3D cutting path restarts at the root with a deterministic selector if its budget-checked trial is rejected; a fallback root leaf is not a non-leaf sampler call. The optional packed and adaptive methods are experimental and are not the paper's resource-bound construction. Exact oracle probes may use rational bisection. Neither finite tests nor Python timings establish operation or working-space bounds. Source implementations include [stopped depth](../src/stopped_circle_depth.py), [cell predicates](../src/cutting_cell_predicates.py), [spatial coverage](../src/spatial_unit_coverage.py), and [solver](../solver.py).


## Calling the exact 3D reference

From the root of the repository, run `PYTHONPATH=src python3 -B`:

```python
from spatial_unit_coverage import solve
points = [(-1, 0, 0), (1, 0, 0), (0, 0, 0), (3, 0, 0)]
count, centre, labels = solve(points)
assert count == 3 and labels == (0, 1, 2)
assert tuple(i for i, p in enumerate(points) if centre.covers(p)) == labels
```

The two outer covered sites are at distance two: their closed unit balls
touch at the only possible centre. Indices are zero-based and preserve input
labels. The separate `solver.py` is a floating-point prototype, not this
exact rational-input reference.
