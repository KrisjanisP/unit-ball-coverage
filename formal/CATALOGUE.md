# Formalized-result guide

This guide explains the early results in words. The complete list of
2,145 results with one-line summaries is [catalogue.json](catalogue.json);
the [README](README.md) maps the manuscript's theorems to it.

## Shared vocabulary

An indexed constraint has the form `b i <= f i x`. Labels `i` remain distinct
even when two constraints are equal. `Feasible K f b s` means that some point
of `K` satisfies every label in the finite subset `s`. The inequalities are
closed: equality counts. `depth f b x` counts all satisfied labels at `x`.

An outward shift replaces `b i` by `b i - delta i`, with `delta i >= 0`.
It weakens the inequality. A shift can be independent for each label.

## `Lumii.CompactExpansion`

Source: [Lumii/CompactExpansion.lean](Lumii/CompactExpansion.lean).

- `feasible_becomes_strict`: a witness for a subset still works, now with
  strict inequalities, if every shift on that subset is positive. No topology
  is required. This does not assert anything about previously infeasible sets.
- `fixed_subset_expansion`: if `K` is compact and each `f i` is continuous
  on `K`, some positive shift bound preserves one finite subset's feasibility.
- `compact_expansion_preserves_all_subsets`: with a finite index type,
  one positive bound works for every subset simultaneously. The same bound
  allows every independent nonnegative shift strictly below it. Empty domains,
  empty subsets, and repeated constraints are included.
- `certificate_from_preserved_feasibility`: if subset feasibility is
  preserved, a witness after expansion proves that the same index subset
  has some original witness. It does not say the expanded point itself
  satisfies the original thresholds, nor compute an original witness.

Proof idea: an infeasible finite subset has a positive maximum violation
everywhere. Compactness and continuity give a positive uniform lower bound.
Finitely many subset bounds have a positive common lower bound. This is an
existence proof, not an efficient algorithm for selecting the bound.

## `Lumii.CoverageThresholds`

Source: [Lumii/CoverageThresholds.lean](Lumii/CoverageThresholds.lean).

- `coverage_threshold_iff`: a point with depth at least `k` exists exactly
  when a feasible label subset of cardinality at least `k` exists.
- `thresholds_preserved_of_subsets_preserved`: any equivalence of feasible
  subsets preserves every attainable coverage threshold. No topology is needed.
- `compact_expansion_preserves_coverage_thresholds`: the compact expansion
  bound therefore preserves every threshold `k` simultaneously. For a nonempty
  domain this implies the optimum count is unchanged. The theorem deliberately
  states threshold attainability, not a maximum on an empty domain.

These three results connect subset preservation to the optimization question.
They do not formalize circle arrangements, symbolic genericity, uniform
deterministic sorting, workspace, or asymptotic runtime.

## `Lumii.LimitCoverage`

[Source](Lumii/LimitCoverage.lean). The earlier subset certificate gives *some*
original witness. `limit_point_optimal` proves that a *specified limit point*
is optimal. Scores must be continuous there; relaxed thresholds converge to
the originals and are eventually no stronger. The limit belongs to the
comparison domain, and the moving point eventually matches or beats each fixed
competitor. For finite labels the full covered label set eventually agrees.
The key lemma `eventually_covered_labels_subset` needs no optimality: a strict
violation at the limit persists nearby, simultaneously for all violated labels.

`closedBall_limit_winner` specializes this to distance and radius. Inflated
radii need only converge from above; they need not decrease monotonically.
Repeated locations have separate labels. The statement assumes convergence
of the selected centres and their optimality at the working radii.

## `Lumii.AnchorCoverage`

[Source](Lumii/AnchorCoverage.lean). This is the anchor reduction used by
the fixed-dimensional paper. It works with the original closed balls.

- `exists_frontier_member_of_closed_inter`: in a preconnected space, a
  nonempty proper intersection of finitely many closed sets contains a
  point on the frontier of an individual member. Applied on a section
  sphere, the frontier is relative to that sphere.
- `exists_tight_closedBall_max`: take a nonempty finite labelled input in a
  nontrivial real normed space and a common radius \(r\ge0\). **Some** global
  maximizer has a site at distance exactly \(r\). No maximizer is assumed
  as an input: the bounded natural-valued score attains a maximum. The
  balls of the covered labels intersect in a nonempty proper closed set.
  Moving to the frontier given by the first theorem keeps all those labels.
- `dist_anchor_le_iff`: in a real inner-product space, on \(\|u\|=r\),
  the ball with centre \(p+u\) covers \(q\) exactly when
  \(\|q-p\|^2/2\le\langle q-p,u\rangle\). The proof divides by neither
  \(r\) nor \(\|q-p\|\). `closedBallDepth_on_anchor` lifts this to equality
  of the two counts, including for coincident sites with distinct labels.
- `optimal_of_anchor_cap_maxima`: suppose that each input anchor is
  supplied a vector maximizing its cap count on its radius-\(r\) sphere.
  Selecting any greatest returned score gives an optimal ambient centre.
  The cap membership predicate at that centre identifies precisely the
  original covered labels. This contract neither implements the cap
  solver nor bounds its running time.

## `Lumii.BallSections`

[Source](Lumii/BallSections.lean). Arbitrary individual nonnegative radii and
weights replace the common-radius cardinality version. `exists_tight_ballWeight_max`
gives an optimal centre on one closed ball boundary.
`dist_eq_of_mem_affineSpan` shows the distance difference to two centres is
constant on the affine span of a finite site set. `isPreconnected_ballSection`
proves a nonempty fixed-distance section of affinely independent sites is
preconnected while at least one dimension remains. On a preconnected section,
`exists_new_tight_site` finds a site outside the affine span whose addition keeps
a global optimum if the chosen section representative is not optimal.
`dist_le_iff_inner` rewrites a closed ball test on a sphere as a closed halfspace
test. `ballSection_caps` turns a nonempty (dim E - 2)-site section into the image
of the unit two-sphere under `z ↦ h + rho • L z` and rewrites every ball test as
a closed cap inequality. `sections_suffice` is the resulting sufficient-sections
theorem for every D >= 3, allowing arbitrary nonnegative radii and weights.

## `Lumii.CapTransfer`

[Source](Lumii/CapTransfer.lean). Weighted closed caps on the unit two-sphere
and weighted planar circles with independent nonnegative inside/outside weights.
The reverse reduction uses two spherical caps for each planar circle.
`capWeight_planarCaps_lift`, `capWeight_planarCaps_north` and
`circleScore_planarPointOfCap` identify the scores pointwise;
`planar_max_of_cap_max` and `planar_solver_from_cap_solver` map any cap maximizer
back to a planar maximizer, including the north pole via an explicit far-right
point. The forward two-call construction:
`capWeight_decomp` splits full, regular and singleton caps;
`capWeight_lift_eq` computes the lifted score; `secondPlanar_mem_tipPoints` and
`secondPlanar_tip_max` show the tip-forcing second call returns a best finite
singleton tip; `solveAdmissible_spec` compares north, the first regular lift and
the second lift; and `cap_solver_from_planar_solver` produces an exact weighted
cap solver from any exact planar solver, calling it at most twice.
`card_secondIndex_le_two_mul`, `card_regIndex_le_two_mul` and
`card_planarCapIndex` record the at-most-2m record bounds. No general position
or distinct-support hypothesis is used.

## `Lumii.WeightedPlacement`

[Source](Lumii/WeightedPlacement.lean). `exists_last_section_maximizer` uses
`BallSections.ballSection_caps` and `CapTransfer.cap_solver_from_planar_solver`
to supply a section maximizer for a nonempty (dim E - 2)-site section with
arbitrary radii and nonnegative weights. `weighted_placement_of_planar` combines
these candidates with `BallSections.sections_suffice` to obtain an ambient
variable-radius weighted optimum in D >= 3 from an exact planar solver.
`unit_ball_placement_D2` handles dimension two by an orthonormal identification
with the Euclidean plane, and `unit_ball_placement_of_planar` covers every
D >= 2. `indexedPlanarSolve_spec` discharges the planar solver hypothesis with
the finite candidate scan of `PlanarCandidates` on arbitrary indexed circle
families; `unit_ball_placement_main` and `unit_ball_placement_result` therefore
prove weighted unit-ball optimality and the exact covered index set with no
solver assumption. No running-time or workspace bound is asserted here.

## From planar circle depth to a 3D ball

Read [`Lumii.SpatialCoverage`](Lumii/SpatialCoverage.lean) for the application.
`place_spec` assumes an exact solver only for **planar** circles: each active
label counts on a closed disk or a closed exterior of positive squared
radius. It concludes that the returned 3D centre attains the maximum count
and that the returned indices are exactly the labels within distance one of
that centre. There is no distinctness, spanning or general-position hypothesis.
The empty family returns the origin and an empty set. The result concerns
the Lean reduction, not the runtime or the Python implementation.

- [`StereographicCaps`](Lumii/StereographicCaps.lean): `project_lift` and
  `lift_project` are inverse identities between the plane and the sphere
  **minus north**. Substitution in a closed cap gives a quadratic inequality.
  If the normal's last coordinate minus the threshold is negative, the
  image is a closed disk; if positive, a closed exterior. At zero it is a
  linear inequality, a genuine half-plane for a regular cap. A nonzero
  coefficient alone does not imply positive squared radius: `radiusSq_pos`
  also requires the absolute threshold to be strictly smaller than the norm
  of the normal.
- [`CapFrame`](Lumii/CapFrame.lean): `chosenFrame_off` verifies the actual
  pole rule. Keep north if possible; otherwise choose an abscissa to the
  right of the vertical boundary lines, then a height above all circles and
  remaining line crossings there. Reflect the lift of that point to north.
  In the resulting coordinates no regular cap projects to a line.
- [`CapClassification`](Lumii/CapClassification.lean) and
  [`SphereDepth`](Lumii/SphereDepth.lean): the lower extremal threshold
  gives a full cap, the positive upper one gives a singleton for a nonzero
  normal, and a zero normal gives a constant test. Count original labels
  at the pole, all singleton tips and the lifted planar winner. A full
  count at that lift can exceed its planar count plus the number of full
  caps, since it may also hit a singleton. `best_in_frame` undoes the
  reflection and preserves the entire covered index set.
- [`SpatialCoverage`](Lumii/SpatialCoverage.lean): `deepestCap_spec`
  discharges the cap-maximizer hypothesis of the previous anchor theorem
  using the planar contract. `exists_exact_on_circles` shows the contract
  is nonvacuous by attainment of a bounded natural-valued score. This last
  proof uses classical choice; it does not construct a fast planar solver.
- [`CircleGrouping`](Lumii/CircleGrouping.lean): `grouped_score_eq` proves
  that grouping labels by centre and squared radius preserves the count at
  every planar point. The inside and outside multiplicities **both** count
  on the boundary. `place_grouped_spec` therefore needs only a planar solver
  on distinct circles with these two natural weights. This is the interface
  used by unweighted 3D sites. The [cutting theorem](#lumiiplanecut)
  treats general nonnegative real weights and counts planar instructions.

## A finite planar solver with no outside solver hypothesis

[`PlanarCandidates`](Lumii/PlanarCandidates.lean) instantiates the previous
contract by a direct search. It tests the origin, the rightmost point of
each circle, and the contacts of distinct circles. The two
[circle-intersection formulas](Lumii/PlanarContacts.lean) give exactly the
points satisfying both rim equations; a tangency gives a single point.

Why can the list replace the entire plane? For any point \(x\), intersect
all the closed sides that contain it. If the origin is not in that
intersection, a boundary point satisfies the same sides and lies on some
rim \(C\). If the mark on \(C\) does not work, take a boundary relative
to the connected circle \(C\): a different rim is tight there.
[`exists_feature_retaining`](Lumii/PlanarFrontier.lean) proves this even when
only exterior sides were requested. The argument preserves both sides at
an equality, so it works for arbitrary **nonnegative real weights**.

`real_solver_spec` proves that scanning this list attains the maximum over
the plane. For natural weights, `PlanarCandidates.place_spec` now returns
an optimal 3D centre, count and exact original indices with **no solver
argument or optimality hypothesis**. Lean bounds the candidate count by
\(1+m+2m^2\); the direct method can rescore each candidate against all
\(m\) circles. The cutting search uses this result to prove that a
winning witness exists, without running the global scan.

## `Lumii.PlaneCut`

[Import the cutting modules](Lumii/PlaneCut.lean). The main theorem is
[`Ram.grouped_planar_depth`](Lumii/PlaneCut/Ram/Fast.lean). For \(m\ge1\)
labelled circles with ordinary positive radii and independent nonnegative
real weights, one deterministic machine returns a point of greatest depth
and its exact score. The inside weight pays throughout the closed disk,
the outside weight throughout its closed exterior, **both** on the rim.
Coincidences, tangencies and multiple intersections are allowed.

Write \(k\) for the number of distinct pairs (centre, radius). One finite
program and positive natural constants \(T,W\) are fixed before the input
size, circles or weights. The same execution satisfies

\[
 t\le T\bigl(m(1+\lceil\log_2 m\rceil)+k^2\bigr),\qquad
 t\le Tm^2,\qquad \text{live words at every step}\le Wm.
\]

[`Ram.Fast.indexed`](Lumii/PlaneCut/Ram/Fast/Run.lean) chooses the winning
point **before** quantifying over permutations of the input rows. Even if
an entire rim maximizes the score, all orders give the same answer.
`Ram.Fast.empty` gives the origin and zero in constant time and space.

**Why the bound depends on distinct rims.** The input tape contains five
words per row: two centre coordinates, radius, inside and outside weights.
The [sort](Lumii/PlaneCut/Ram/Fast/Sort.lean) counts the rows, squares each
radius and orders six-word records by the centre coordinates and squared
radius. Squaring is injective on positive radii. A [linear pass](Lumii/PlaneCut/Ram/Fast/Collapse.lean)
sums the two fields of each adjacent run separately. [`Fast.block_spec`](Lumii/PlaneCut/Ram/Fast/Spec.lean)
identifies every resulting key and both weight sums.

The [prefix](Lumii/PlaneCut/Ram/Fast/Prefix.lean) jumps to the relocated
address 87, the first instruction **after** the insertion grouper.
[`Fast.handoff`](Lumii/PlaneCut/Ram/Fast/Run.lean) identifies every later
state with the [relocated](Lumii/PlaneCut/Ram/Device/Relocate.lean) grouped
search. [`Dfs.grouped_spec`](Lumii/PlaneCut/Ram/Dfs/Quadratic.lean) bounds
that search by \(C(k+1)^2\) steps and \(D(k+1)\) live words from any
initial scratch registers, for fixed \(C,D\). The two time budgets
add; their storage budgets take a maximum. [`Ram.closed_planar_depth`](Lumii/PlaneCut/Ram/ClosedDepth.lean)
uses insertion grouping instead. It proves the quadratic bound but can
spend quadratic time grouping distinct rows.

**What the traversal guarantees.** Given a geometric plan, each split
must partition the open parent into new features and open, connected
children with probes. [Ownership](Lumii/PlaneCut/Ownership.lean) composes
these local partitions into disjoint owners of the root interior.
[`planeDepth_spec`](Lumii/PlaneCut/Visit.lean) returns a point, its actual
score and a proof that no planar point scores higher. The root must strictly
enclose every disk and the initial reference point must lie outside the
root. [One explicit split](Lumii/PlaneCut/Box.lean) discharges these
conditions for arbitrary inputs, without guaranteeing short leaf lists.

- [Edges](Lumii/PlaneCut/Edges.lean) provide the vertical and circular
  formulas. [Buckets](Lumii/PlaneCut/Buckets.lean) sorts only contact
  records, then prepends the distinct keys in each tie without a membership
  scan. [Sweep](Lumii/PlaneCut/Sweep.lean) computes the event score and
  the following interval score independently from the incoming interval.
  [`Edge.search_spec`](Lumii/PlaneCut/Boundary.lean) covers a supporting
  rim, simultaneous contacts, tangencies and empty streams. The
  [two-circle control](Lumii/PlaneCut/Tangent.lean) has scores \(1,4,2\);
  the returned pair is exactly \(((0,0),4)\).
- [Cells](Lumii/PlaneCut/Cells.lean) proves that a discarded key can be
  scored at the probe everywhere **inside** the child. New boundary
  features use the parent record. At a leaf the local and global candidate
  lists agree after restriction to the cell. An empty restriction preserves
  the incumbent.
- [Bands](Lumii/PlaneCut/Band.lean) permit collapsed end fibres.
  [The finite test](Lumii/PlaneCut/ConflictTest.lean) finds both extrema
  among at most eleven points. A rim meeting the open band requires strict
  inequalities on both sides of the squared radius. A rim entirely inside
  counts; contact only with the boundary does not.

**How to choose the sample.** For any nonempty family of positive-radius
keys, [`Construction.sample_spec`](Lumii/PlaneCut/Construction.lean) bounds
both the sample's meeting pairs and the conflict count of *every* avoided
trapezoid in the parent. It requires no geometric partition or supplied
approximation. One chosen set satisfies both bounds. If every key meets
the parent, `sample_nonempty` rules out an empty sample.

1. [Geometric masks](Lumii/PlaneCut/Trace/Graphs.lean) evaluate the
   [eleven-site test](Lumii/PlaneCut/Trace/CellMasks.lean) and
   [two-contact test](Lumii/PlaneCut/Trace/PairMasks.lean). A mask is
   one membership bit per key. `Trace.masks_spec` covers every query
   on every list, including repeats, with polynomially many masks.
   The proof uses [threshold pivots](Lumii/PlaneCut/Trace/Pivot.lean):
   a nonempty strict cut has a largest accepted threshold. Testing all
   pivots needs only pairwise comparisons and the empty cut. Subtracting
   normalized thresholds [removes one query term](Lumii/PlaneCut/Trace/Lift.lean).
   Positive denominators and [radical signs](Lumii/PlaneCut/Trace/Root.lean)
   reduce the actual formulas to these comparisons. This construction
   allows extra masks. Only genuine queries must have consistent masks
   on all sublists.
2. [Padding](Lumii/PlaneCut/Reduce/Pad.lean) duplicates a prefix of the
   [ordered keys](Lumii/PlaneCut/Order.lean) up to a power of two.
   [Halving](Lumii/PlaneCut/Reduce/Half.lean) retains one slot per pair.
   For each mask the exact [binomial sum](Lumii/PlaneCut/Reduce/Pascal.lean)
   counts completions exceeding the discrepancy allowance. The sum of
   failure probabilities starts below one by the [tail bound](Lumii/PlaneCut/Reduce/Tail.lean)
   and an [integer cutoff](Lumii/PlaneCut/Reduce/Scale.lean). Selecting the
   cheaper of the two branches keeps it below one until no failure remains.
3. [Equal-sized merges](Lumii/PlaneCut/Reduce/Merge.lean) average the two
   frequency errors. [Root shortening](Lumii/PlaneCut/Reduce/Trim.lean)
   adds a geometric sum. [`compress_spec`](Lumii/PlaneCut/Reduce/Compress.lean)
   gives error at most \(1/(16\rho)\) against the padded frequencies,
   with at most a fixed multiple of \(\rho^4\) slots. These multiplicities
   affect sampling only. The [dyadic parameter search](Lumii/PlaneCut/Reduce/Tune.lean)
   terminates using integer comparisons.
4. [`Construction.summary`](Lumii/PlaneCut/Construction.lean) supplies
   `Approximates`. The [conditional-mean algorithm](Lumii/PlaneCut/Select.lean)
   hits every heavy mask and limits sampled meetings. The [transfer
   proof](Lumii/PlaneCut/Transfer.lean) uses the single-circle estimates
   twice to bound the pair rate. Given `Draws`, `Construction.builds`
   derives the remaining builder contracts and `Construction.indexed_spec`
   optimizes the original indexed weighted score, including coincident inputs.

**What has been counted.** With \(s\) keys at one parent, at most
\(2s\) records are emitted per edge. The initial scan and corrections
charge at most \(9s\) summand evaluations per edge.
Across disjoint parents [pair counts](Lumii/PlaneCut/Pairs.lean) sum to
at most \(k^2\), where \(k\) is the distinct count at the root.
[Budget](Lumii/PlaneCut/Budget.lean) derives level sizes, list thresholds
and the leaf bound. For \(k>0\) and fixed builder parameters,
[Charges](Lumii/PlaneCut/Charges.lean)
proves a quadratic sum of scoring and conflict-test charges and at most
\(4k\) active keys plus frame records on a live path. `resources` additionally
assumes a bound \(C(s+1)(1+\log(s+1))^\beta\) on each invocation's local
work and \(D(s+1)\) on its frame including pending work and scratch. It
then bounds total work by a constant times \(k^2\) and peak words by \(4Dk\).
These charges concern the grouped search; preprocessing is separate.

For \(s>0\), the two passes and final sample use [fewer than \(2s\)
catalogue requests](Lumii/PlaneCut/Reduce/Requests.lean), each with
\(O((1+\log(s+1))^4)\) slots. [`Construction.mask_budget`](Lumii/PlaneCut/Reduce/Volume.lean)
charges \((1+\#\text{masks})(1+\#\text{slots})^d\) per request, for any
fixed natural \(d\). Assuming `Draws`, its sum is quadratic and the
peak of the per-call reserves is linear. A reserve pays for the largest
request and one waiting summary per merge level. These are mathematical
charges, not a proof of the time to generate or compare masks.

**The concrete subdivision.** [`Wall.draws`](Lumii/PlaneCut/Wall/Drawing.lean)
discharges `Draws`. The construction groups equal heights on each marked
vertical line. It joins adjacent open gaps until a boundary stops the
wall. It counts starts of children separately from the total number of
children, edges and vertices: a subdivided wall can have many features
without producing more children. [`Stopped.indexed_spec`](Lumii/PlaneCut/Stopped.lean)
therefore needs no geometric or sampling oracle.

**From the solver to instructions.** There are three different cost statements.

1. [`Stopped.measure_spec`](Lumii/PlaneCut/Measure.lean) bounds the
   structural work and peak reserve of the weighted list program by
   \(C(m+1)^2\) and \(D(m+1)\), where \(m\) counts original labels.
   The same run returns the exact score and a point attaining it. The
   [stage](Lumii/PlaneCut/Weighted/Stage.lean) charges compression, selection,
   drawing scans, boundary sweeps and child preparation. Comparisons may
   depend on input order; [the returned answer](Lumii/PlaneCut/Weighted/Execute.lean)
   does not.
2. [`Stopped.cpu_indexed`](Lumii/PlaneCut/Control/Stop.lean) bounds
   controller transitions and encoded state width. The controller can
   still invoke a whole local operation in one transition. Encoding a
   list in five words per row does not make copying that list constant-time.
3. [The device](Lumii/PlaneCut/Ram/Device.lean) charges individual stack
   operations, scalar instructions, branches and jumps. The linked
   traversal uses 15 registers, an operand stack and three tapes. Its
   space bound includes the input and the saved caller frames at every
   instruction. [`Dfs.base_indexed`](Lumii/PlaneCut/Ram/Dfs/Linked.lean)
   gives an unconditional machine theorem below the fixed **distinct
   support** cutoff. The number of duplicate input rows is unrestricted.
   A [bounded leaf](Lumii/PlaneCut/Ram/Leaf.lean) tests all valid candidate
   slots, retaining an incumbent on equal score and using coordinate order
   to resolve ties among improvements.

[Merge sort](Lumii/PlaneCut/Ram/TapeSort.lean) runs on arbitrarily long
lists of six-word records with a fixed comparison expression. Logical run counts
protect nonempty caller suffixes. The [padding segment](Lumii/PlaneCut/Ram/Pad.lean)
orders the keys by centre coordinates and squared radius, then duplicates
the required prefix while retaining the original weighted rows.

**How the machine implements a split.** The `AfterPad` premise of
[`Dfs.padded_indexed`](Lumii/PlaneCut/Ram/Dfs/AfterPad.lean) is discharged
by [`Dfs.complete`](Lumii/PlaneCut/Ram/Dfs/Quadratic.lean).

1. [`Generator.halver`](Lumii/PlaneCut/Ram/Generator.lean) implements the
   two mask catalogues, [duplicate removal](Lumii/PlaneCut/Ram/Masks/Unique.lean)
   and [streamed binomial counts](Lumii/PlaneCut/Ram/Halve/Pascal.lean).
   One segment handles unbounded eligible widths. [Compression](Lumii/PlaneCut/Ram/Compress.lean)
   merges depth first and shortens the final list to a fixed capacity.
2. Only that shortened list goes to [`Local.plotter`](Lumii/PlaneCut/Ram/Local/Plot.lean)
   for the final table, sample, cuts and saved children. The parent count
   and depth are scalar inputs; the suspended rows stay on a tape. For
   each consistent path of numerical tests there are expressions for the
   output valid on a set in the path's filter. [Compactness](Lumii/PlaneCut/Ram/Local.lean)
   gives a finite decision tree, [compiled into instructions](Lumii/PlaneCut/Ram/Local/Part.lean)
   for each allowed length. This construction uses the fixed capacity,
   never a bound on the initial input size.
3. [`Events.edge_run`](Lumii/PlaneCut/Ram/Events/Edge.lean) implements the
   sorted contact sweep. [`Boundary.run`](Lumii/PlaneCut/Ram/Boundary.lean)
   scores the drawing, restores the parent rows and supplies the child
   queue. [`Dfs.solver_linked`](Lumii/PlaneCut/Ram/Dfs/Quadratic.lean)
   combines these segments with the leaf and the depth-first traversal.

[`Fast.root_split`](Lumii/PlaneCut/Ram/Fast/Run.lean) locates the split
and subsequent child visitor in the actual instruction trace whenever
the number of distinct rims reaches the cutoff. The [output predicate](Lumii/PlaneCut/Ram/Device.lean)
requires a program counter beyond the last instruction and three answer
words. An in-program stall cannot count as success. The only [scalar
literals](Lumii/PlaneCut/Ram/Stack.lean) are zero and one; arithmetic
includes guarded division and square root. Classical choice selects a
finite program once. There is no choice instruction, extracted practical
ROM, bit-complexity claim or verification of the Python solver.

## `Lumii.SplitSchedule`

[Source](Lumii/SplitSchedule.lean). An abstract trace selects a seed from a
pending interval and returns at most one nonempty interval per aborted side.
`seed_potential` proves `seeds + finalComponents ≤ initialComponents + aborts`
for *every prefix*, including the empty trace. `single_component_seed_guard`
specializes this to 47 seeds given one initial component and at most 23 aborts
in each direction. The geometric abort bounds, the link count, and the
identification of a program run with such a trace are separate results.

## `Lumii.TraversalCounts`

[Source](Lumii/TraversalCounts.lean). Every finite word over convex, L, R and
F visits has a convex-run encoding (`decode_surjective`); `Word.length_decode`
checks that its raw count is the decoded length. `witnessedCount_eq` counts
positions with both an earlier and a later same-type occurrence. Its L and R
specializations justify discarding at most two positions per type per word.

`sum_rawLength_le_essential_add` bounds total length by
`V + 3*(L + R + F) + 14*M`, where `M` is the number of words, `V` counts
interiors of convex runs, `L/R` are the witnessed visits, and `F` counts **all**
far visits. The factor 3 pays for the barrier itself and up to two convex run
endpoints. Occurrences count with multiplicity even for repeated words.
In the planar application these are the radially split, dummy-contracted
counting words. The geometric bounds on `V, L, R, F` and the comparison to
uncontracted arc visits remain in the informal geometric proof.
