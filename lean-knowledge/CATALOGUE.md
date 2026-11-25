# Formalized-result guide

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
  used by unweighted 3D sites; no general real-weight solver or time bound
  is certified.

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
\(m\) circles. It is distinct from the paper's faster cutting algorithm,
whose running time and space are not Lean-checked.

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
