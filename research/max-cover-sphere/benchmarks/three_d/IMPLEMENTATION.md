# Exact 3D implementation notes

`src/spatial_unit_coverage.py:solve(points)` now requires neither a schedule
nor an external oracle. Its two main modes are:

- `cutting`: for each anchor, project the regular caps to signed disks. Try a
  stopped-circle hierarchy, choosing at most `rho` evenly spaced supports in
  centre order per parent. Default trial factor: 3. Before admitting a batch,
  check **every** child list against the destination threshold and charge the
  whole batch to that level's capacity, including pending siblings (multiplier
  64). If either check fails, discard the trial's winner and tree and restart
  that anchor's planar problem from the root.
- `sweep`: the **same** anchors, pole selection, projection, grouping semantics,
  exact arithmetic, lift and output scan. On each circle, sort the contacts on
  each semicircle, group ties, score the closed event, then change the strict
  side only for transversals. Both extrema and an exterior point are scored.
  This is independent of the cutting tree.

Both return `(count, exact_centre, original_indices)`. Points exactly one unit
from the centre count. The older `schedule=` API still runs prescribed cuts;
`method='adaptive'` uses unchecked singleton nominations and a leaf size, not
the paper's cell-budget guarantee. The older floating-point spherical sweep
in `solver.py` is a separate practical comparator.

The timed cutting path needs no precision-dependent search for a midpoint.
Slab order is obtained from comparisons at the left and right ends; two
distinct graphs tied at both ends can be ordered at the rational mean
abscissa of their two contacts. The extrema test also tells which side is
constant on a child, so no probe point is needed for its offset. On a new
edge, one-sided signs initialize the sweep; the value on an open gap cannot
exceed the value at its endpoints, because the sets are closed and weights
are nonnegative. Thus testing interior contacts and the separately owned
endpoints suffices for the *global* maximum, even when no interior point is
returned for an edge without contacts.

## What a restart does

It runs the deterministic construction at its own sufficient fixed factor.
Two fixed factors are safe: the failed trial has its own bounded geometric
level sum; the restarted tree has another. For small input the restarted root
is already a candidate leaf, so no catalogue is constructed. This fallback is
an exhaustive candidate **scan**, not a call to the sweep or to the test oracle.
Counters distinguish accepted splits, discarded trial work, restarts and root
leaves. A trial that accepts its cuts finishes with small lists without the
restart. This distinction matters when interpreting the timings.

For a non-leaf fallback, `cutting_merge_net.select_supports` pads the slots,
conditionally halves the lists at merges, and selects a heavy net with a
contact-pair penalty. Padding affects sampling mass, never a coverage weight.
If the number of supports is at most the constant draw budget, drawing them
all already meets both the conflict and pair bounds. The size constants of
the general path are intentionally conservative: the benchmark does **not**
exercise large geometric merge-reduce. Its halving and conditional selection
are tested separately with small explicit catalogues.

## Why the trace catalogue covers the geometry

`cutting_trace_catalogue.catalogue(slots)` does not require an enumerated list
of possible cells from the user. It takes a polynomial overestimate of the
set of traces, as permitted in Appendix B. For a fixed query, write a candidate
circle as centre `(u,v)` and positive squared radius `s`.

1. **Rim versus open cell.** Take the signs of the circle power at the four
   corners, the permitted perpendicular feet on straight sides, the circle
   centre when in the closure, and the extrema on curved sides. For a side
   supported on centre `z` and squared radius `R`, put `d=(u,v)-z`,
   `H=d·d`. If `H>0`, the only smooth extrema are `z ± sqrt(R/H) d`.
   The powers there are `H+R-s ∓ 2 sqrt(HR)`. Testing a vertical bound on
   an extremum needs the signs of a constant, `d.x`, and
   `H*(z.x-bound)^2 - R*d.x^2`; branch choice uses `d.y`.
   If `H=0` the power is constant on that arc. Endpoint/foot membership and
   the centre's position relative to a circular branch use ordinate and
   power signs. Positive and negative extrema are both necessary for a rim
   to meet the **open** cell. These tests use fewer than 100 polynomial
   signs of degree at most 4 in `(u,v,s)`.
2. **Contact of a fixed circle `q` with the candidate, inside the open
   cell.** Put `d=(u,v)-q.centre`, `H=d·d`, `T=H+q.r2-s` and
   `D=4*H*q.r2-T*T`. Exclude `H=0` and `D<0`. The two contact points are
   `q.centre+(T*d ± sqrt(D)*perp(d))/(2*H)`. Test both strict vertical
   bounds and the two side heights. For a curved side, its ordinate
   relative to the point and its circle power suffice. On the rim of `q`,
   that power is *affine* in the point: subtract the zero power of `q`.
   Every comparison therefore reduces to the sign of `A+B sqrt(D)`,
   where `deg A <= 3`, `deg B <= 1`. The three polynomial signs of `A`,
   `B`, `A²-B²D` decide it, including zero and tangency. This also takes
   fewer than 100 signs, each of degree at most 6.

Thus each query is a Boolean function of at most `H0=512` ternary signs of
polynomials of degree at most 8 in the slot coordinates. Allow *any* such
function and polynomial coefficients; all genuine queries remain, and this
larger family restricts consistently to sublists. The 165 monomials of total
degree at most 8 give the slot's feature row. A coefficient vector gives
one homogeneous linear form on these rows.

`linear_signs` first restricts to independent columns. In this essential
central arrangement every closed full-dimensional cone is pointed. Every
face is generated by compatible extreme rays; each ray is the intersection
of independent hyperplanes of rank `rank-1`. Enumerate the two directions
of each such null line by rational elimination. Taking compatible sign
unions enumerates the signs of positive sums of rays, including every
face interior and the zero face. For several forms, refine partitions of the
slot list, then emit all unions of their sign classes. Equal rows, including
duplicate padded slots, cannot be separated. On at most `H0+1` distinct
rows, one affine zero set per point but the last can separate all rows;
in that bounded case directly enumerate unions of distinct-label classes.

There are at most `4^165 (n+1)^165` one-form sign patterns on `n` slots
(the face recurrence adds at most twice the number induced on the new
hyperplane). Thus even allowing every truth table, the catalogue is bounded
by `2^L (n+1)^d`, with `d=165*512`, `L=3^512+2*d+2`. These are fixed
constants. We store `L` logarithmically as an ordinary integer exponent;
we never allocate an array of length `2^L`. The non-leaf fallback uses the
actual catalogue on the small lists of the merge-reduce, not all subsets of
an unbounded original input.

For the sufficient fixed shrink factor, a loose bound on the number of
children in one stopped subdivision of `t` supports, with `P` intersecting
pairs inside the cell, is `256*(1+t+P)`: each circle has at most eight
contacts with the four parent sides (discard a coincident branch), two
vertical extrema, and at most four incident marks per meeting pair in total.
The resulting arc pieces and the at most two walls per mark can each add at
most one face. Artificial divisions of an edge for scoring do not create
extra open cells. With `eta=1/(16*rho)`, `sufficient_rho()` checks the
recurrence coefficient `256*(1+t+t²/(4*rho)) <= rho²/2` using integers.
The pair-dependent term is charged across disjoint parents as in the paper.

These are implementation arguments, not a formal certification of this
Python program. A real-RAM operation estimate is not a bound on the cost of
Python `Fraction`, radical comparisons, hash tables, or interpreter overhead.
