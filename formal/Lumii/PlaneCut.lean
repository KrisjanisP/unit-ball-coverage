import Lumii.PlaneCut.Measure
import Lumii.PlaneCut.Control.Stop
import Lumii.PlaneCut.Control.Pass
import Lumii.PlaneCut.Ram.Fast
import Lumii.PlaneCut.Tangent

/-!
Planar cutting search for weighted closed disks and exteriors.

`Ram.grouped_planar_depth` gives one deterministic machine on ordinary
radii. With m rows and k distinct supports it takes O(m log(m+1) + k^2)
instructions, hence O(m^2), and O(m) live words including the input.
`Ram.Fast.empty` covers the empty tape. `Ram.Fast.indexed` gives the
same point and score for every input ordering. `Ram.closed_planar_depth`
and `Ram.Dfs.quadratic_indexed` give quadratic bounds using insertion
grouping on ordinary and squared radii, respectively.

* `planeDepth_spec` checks a traversal given a geometric partition.
* `Trace.masks_spec` covers both query families on any list of slots.
* `Construction.sample_spec` supplies the sample and proves both bounds.
* `Wall.draws` proves the partition and size contracts for stopped walls.
* `Stopped.indexed_spec` gives an attaining point for the original score.
* `Stopped.check_budget` counts score and conflict checks and active keys.
* `Stopped.mask_budget` bounds polynomial charges for mask requests.
* `Stopped.counters` adds the sort and halving counters and frame reserves.
* `Trace.table_spec` verifies direct mask construction and list halving.
* `Stopped.measure_spec` binds optimality, the work sum and the peak
  reserve for the grouped traversal to one run on the original labels.
* `Stopped.cpu_indexed` counts controller transitions on every input
  ordering, including each child-scan instruction and every paused state.
* `Control.Banks.scan_spec` implements a whole child scan by separate
  scalar and row stacks, leaving the suspended frames untouched.
* `Ram.Dfs.base_indexed` runs a fixed ROM from raw rows through
  answer emission when the distinct support count is below the ratio.
* `Ram.TapeSort.sort_run` compiles merge sort with counted runs on
  three tapes. `Ram.Pad.run` constructs the exact padded key list.
* `Ram.Events.edge_run` implements the sparse open-edge sweep.
  `Ram.Boundary.run` scores a drawing, restores all active rows and
  emits the exact queue for the next depth-first visit.
* `Ram.Generator.halver` supplies the paired halver used by
  `Ram.Compress.run` for depth-first merges and root shortening.
* `Ram.Dfs.plots` constructs the remaining bounded drawing routine.
  `Ram.Dfs.complete` supplies the whole split after padding.
* `Ram.Dfs.solver_spec` bounds instructions and every prefix's live
  words, including the input, on a list of any length.
* `Ram.Fast.handoff` links weighted sorting and adjacent tie grouping
  directly to the search on one row per distinct support.
* `Ram.Fast.root_split` locates the split and subsequent child
  visit in the trace whenever the distinct count reaches the cutoff.
* `Trapezoid.resources` sums supplied work and live-frame charges.
-/
