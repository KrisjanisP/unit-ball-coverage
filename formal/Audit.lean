import Lumii
import MaxCover

/-! ## Library catalogue: statements and transitive dependency audit -/

#print Lumii.Feasible
#print Lumii.depth
#print Lumii.compact_expansion_preserves_all_subsets
#print Lumii.compact_expansion_preserves_coverage_thresholds
#print axioms Lumii.feasible_becomes_strict
#print axioms Lumii.fixed_subset_expansion
#print axioms Lumii.compact_expansion_preserves_all_subsets
#print axioms Lumii.certificate_from_preserved_feasibility
#print axioms Lumii.coverage_threshold_iff
#print axioms Lumii.thresholds_preserved_of_subsets_preserved
#print axioms Lumii.compact_expansion_preserves_coverage_thresholds
#print axioms Lumii.eventually_covered_labels_subset
#print axioms Lumii.limit_point_optimal
#print axioms Lumii.closedBall_limit_winner
#check Lumii.exists_tight_closedBall_max
#check Lumii.optimal_of_anchor_cap_maxima
#print axioms Lumii.exists_frontier_member_of_closed_inter
#print axioms Lumii.exists_tight_closedBall_max
#print axioms Lumii.dist_anchor_le_iff
#print axioms Lumii.closedBallDepth_on_anchor
#print axioms Lumii.optimal_of_anchor_cap_maxima
#check Lumii.SpatialCoverage.ExactOnCircles
#check Lumii.SpatialCoverage.place_spec
#print axioms Lumii.SphereChart.norm_lift
#print axioms Lumii.SphereChart.lift_ne_north
#print axioms Lumii.SphereChart.project_lift
#print axioms Lumii.SphereChart.lift_project
#print axioms Lumii.SphereChart.cap_lift_iff_quadratic
#print axioms Lumii.SphereChart.cap_lift_iff_halfplane
#print axioms Lumii.SphereChart.transverse_ne_zero
#print axioms Lumii.SphereChart.cap_lift_iff_side
#print axioms Lumii.SphereChart.radiusSq_pos
#print axioms Lumii.SphereChart.chosenFrame_off
#print axioms Lumii.SphereDepth.singleton_cap_iff
#print axioms Lumii.SphereDepth.cap_iff_cases
#print axioms Lumii.SphereDepth.optimal_of_planar_winner
#print axioms Lumii.SphereDepth.labels_in_frame
#print axioms Lumii.SphereDepth.best_in_frame
#print axioms Lumii.SpatialCoverage.exists_exact_on_circles
#print axioms Lumii.SpatialCoverage.deepestCap_spec
#print axioms Lumii.SpatialCoverage.place_spec
#check Lumii.SpatialCoverage.ExactOnGroups
#check Lumii.SpatialCoverage.place_grouped_spec
#print axioms Lumii.SpatialCoverage.grouped_score_eq
#print axioms Lumii.SpatialCoverage.grouped_solver_exact
#print axioms Lumii.SpatialCoverage.exists_exact_on_groups
#print axioms Lumii.SpatialCoverage.place_grouped_spec
#check Lumii.PlanarCandidates.bestOn
#check Lumii.PlanarCandidates.real_solver_spec
#check Lumii.PlanarCandidates.place_spec
#print axioms Lumii.PlanarCandidates.rightMark_on
#print axioms Lumii.PlanarCandidates.card_pairPoints_le
#print axioms Lumii.PlanarCandidates.mem_pairPoints_iff
#print axioms Lumii.PlanarCandidates.exists_feature_retaining
#print axioms Lumii.PlanarCandidates.card_witnesses_le
#print axioms Lumii.PlanarCandidates.exists_witness_retaining
#print axioms Lumii.PlanarCandidates.solve_spec
#print axioms Lumii.PlanarCandidates.real_solver_spec
#print axioms Lumii.PlanarCandidates.exact_on_groups
#print axioms Lumii.PlanarCandidates.place_spec
#check Lumii.PlaneCut.Edge.search_spec
#check Lumii.PlaneCut.planeDepth_spec
#check Lumii.PlaneCut.Sketch.choose_spec
#check Lumii.PlaneCut.Builder.schedule
#check Lumii.PlaneCut.Trapezoid.indexed_spec
#check Lumii.PlaneCut.Trapezoid.checks_quadratic
#check Lumii.PlaneCut.Trapezoid.resources
#print axioms Lumii.PlaneCut.mem_wallContacts_iff
#print axioms Lumii.PlaneCut.mem_arcContacts_iff
#print axioms Lumii.PlaneCut.Sweep.emitted_length
#print axioms Lumii.PlaneCut.Sweep.sorted_emitted_nodup
#print axioms Lumii.PlaneCut.Sweep.sortedGroups_spec
#print axioms Lumii.PlaneCut.Sweep.start_spec
#print axioms Lumii.PlaneCut.Edge.search_spec
#print axioms Lumii.PlaneCut.Sweep.group_charge
#print axioms Lumii.PlaneCut.Sweep.evaluation_bound
#print axioms Lumii.PlaneCut.Tangent.score_profile
#print axioms Lumii.PlaneCut.Tangent.tied_zero
#print axioms Lumii.PlaneCut.Tangent.search_result
#print axioms Lumii.PlaneCut.child_score
#print axioms Lumii.PlaneCut.leaf_witness_iff
#print axioms Lumii.PlaneCut.conflicts_iff_closure_straddles
#print axioms Lumii.PlaneCut.Band.closure_eq
#print axioms Lumii.PlaneCut.Band.probe_mem
#print axioms Lumii.PlaneCut.Band.preconnected
#print axioms Lumii.PlaneCut.Trapezoid.test_count
#print axioms Lumii.PlaneCut.Trapezoid.reaches_iff
#print axioms Lumii.PlaneCut.Trapezoid.scan_eq
#print axioms Lumii.PlaneCut.finiteMeet_eq
#print axioms Lumii.PlaneCut.owner_partition
#print axioms Lumii.PlaneCut.visit_spec
#print axioms Lumii.PlaneCut.planeDepth_spec
#print axioms Lumii.PlaneCut.box_planeDepth_spec
#print axioms Lumii.PlaneCut.grouped_realScore_eq
#print axioms Lumii.PlaneCut.grouped_planeDepth_spec
#print axioms Lumii.PlaneCut.Sample.greedy_spec
#print axioms Lumii.PlaneCut.Sample.ordered_pairs_le
#print axioms Lumii.PlaneCut.Sample.potential_average
#print axioms Lumii.PlaneCut.Sample.miss_bound
#print axioms Lumii.PlaneCut.Sample.draws_spec
#print axioms Lumii.PlaneCut.delta_bound
#print axioms Lumii.PlaneCut.child_bound
#print axioms Lumii.PlaneCut.Sketch.choose_spec
#print axioms Lumii.PlaneCut.Sample.cutting_parameters
#print axioms Lumii.PlaneCut.level_disjoint
#print axioms Lumii.PlaneCut.sum_unorderedPairCount_le
#print axioms Lumii.PlaneCut.dfsWork_eq_levels
#print axioms Lumii.PlaneCut.Cost.log_work_bound
#print axioms Lumii.PlaneCut.Schedule.level_load
#print axioms Lumii.PlaneCut.Schedule.leaf_load
#print axioms Lumii.PlaneCut.Schedule.next_level
#print axioms Lumii.PlaneCut.Schedule.quadratic
#print axioms Lumii.PlaneCut.Schedule.linear
#print axioms Lumii.PlaneCut.Builder.step
#print axioms Lumii.PlaneCut.Builder.schedule
#print axioms Lumii.PlaneCut.Builder.solve_spec
#print axioms Lumii.PlaneCut.Trapezoid.run_eq_visit
#print axioms Lumii.PlaneCut.Trapezoid.solve_spec
#print axioms Lumii.PlaneCut.Trapezoid.indexed_spec
#print axioms Lumii.PlaneCut.Trapezoid.leaf_iff
#print axioms Lumii.PlaneCut.Trapezoid.root_splits
#print axioms Lumii.PlaneCut.Trapezoid.checks_quadratic
#print axioms Lumii.PlaneCut.Trapezoid.active_linear
#print axioms Lumii.PlaneCut.Trapezoid.resources
#check Lumii.PlaneCut.Trace.masks_spec
#check Lumii.PlaneCut.Reduce.Catalogue.halve_spec
#check Lumii.PlaneCut.Reduce.Catalogue.compress_spec
#check Lumii.PlaneCut.Construction.summary
#check Lumii.PlaneCut.Construction.sample_spec
#check Lumii.PlaneCut.Construction.indexed_spec
#check Lumii.PlaneCut.Construction.mask_budget
#print axioms Lumii.PlaneCut.Listing.key_order
#print axioms Lumii.PlaneCut.Trace.eval_diffs
#print axioms Lumii.PlaneCut.Trace.separated
#print axioms Lumii.PlaneCut.Trace.root_pos_iff
#print axioms Lumii.PlaneCut.Trace.Patterns.encoded
#print axioms Lumii.PlaneCut.Trace.masks_spec
#print axioms Lumii.PlaneCut.Trace.geometric
#print axioms Lumii.PlaneCut.Reduce.pad_spec
#print axioms Lumii.PlaneCut.Reduce.freq_eq
#print axioms Lumii.PlaneCut.Reduce.sum_weight
#print axioms Lumii.PlaneCut.Reduce.pascal_eq
#print axioms Lumii.PlaneCut.Reduce.bad_zero_le
#print axioms Lumii.PlaneCut.Reduce.cutoff_bound
#print axioms Lumii.PlaneCut.Reduce.estimate_average
#print axioms Lumii.PlaneCut.Reduce.retain_spec
#print axioms Lumii.PlaneCut.Reduce.Catalogue.initial_lt
#print axioms Lumii.PlaneCut.Reduce.Catalogue.halve_spec
#print axioms Lumii.PlaneCut.Reduce.Halver.merge_spec
#print axioms Lumii.PlaneCut.Reduce.Halver.trim_bound
#print axioms Lumii.PlaneCut.Reduce.Catalogue.capacity_spec
#print axioms Lumii.PlaneCut.Reduce.Catalogue.compress_spec
#print axioms Lumii.PlaneCut.Reduce.Catalogue.mask_bound
#print axioms Lumii.PlaneCut.Reduce.Catalogue.terminates
#print axioms Lumii.PlaneCut.Reduce.Parameters.summary
#print axioms Lumii.PlaneCut.Trapezoid.square_region
#print axioms Lumii.PlaneCut.Construction.constants
#print axioms Lumii.PlaneCut.Construction.summary
#print axioms Lumii.PlaneCut.Construction.sample_spec
#print axioms Lumii.PlaneCut.Construction.sample_nonempty
#print axioms Lumii.PlaneCut.Construction.builds
#print axioms Lumii.PlaneCut.Construction.indexed_spec
#print axioms Lumii.PlaneCut.Reduce.Catalogue.requests_spec
#print axioms Lumii.PlaneCut.Reduce.Catalogue.width_le
#print axioms Lumii.PlaneCut.Reduce.Catalogue.total_le
#print axioms Lumii.PlaneCut.Reduce.Catalogue.reserve_le
#print axioms Lumii.PlaneCut.Construction.mask_budget
#check Lumii.PlaneCut.Wall.contact_vertex
#check Lumii.PlaneCut.Wall.partition
#check Lumii.PlaneCut.Wall.drawing_count
#check Lumii.PlaneCut.Wall.drawing_total
#check Lumii.PlaneCut.Wall.draws
#check Lumii.PlaneCut.Stopped.indexed_spec
#check Lumii.PlaneCut.Stopped.root_splits
#check Lumii.PlaneCut.Stopped.check_budget
#check Lumii.PlaneCut.Stopped.measure_spec
#check Lumii.PlaneCut.Trace.table_spec
#check Lumii.PlaneCut.Reduce.Machine.charges
#check Lumii.PlaneCut.Trapezoid.runTally_eq
#print axioms Lumii.PlaneCut.Listing.point_order
#print axioms Lumii.PlaneCut.Wall.record_order
#print axioms Lumii.PlaneCut.Wall.run_cover
#print axioms Lumii.PlaneCut.Wall.run_unique
#print axioms Lumii.PlaneCut.Wall.spans_eq
#print axioms Lumii.PlaneCut.Wall.gaps_cover
#print axioms Lumii.PlaneCut.Wall.gaps_unique
#print axioms Lumii.PlaneCut.Wall.domain_open
#print axioms Lumii.PlaneCut.Wall.Good.unique
#print axioms Lumii.PlaneCut.Wall.gap_limit
#print axioms Lumii.PlaneCut.Wall.sidePoints_mem
#print axioms Lumii.PlaneCut.Wall.marks_card
#print axioms Lumii.PlaneCut.Wall.mark_tie
#print axioms Lumii.PlaneCut.Wall.Limit.stop
#print axioms Lumii.PlaneCut.Wall.frontier_column
#print axioms Lumii.PlaneCut.Wall.faces_card
#print axioms Lumii.PlaneCut.Wall.blocked_mark
#print axioms Lumii.PlaneCut.Wall.walls_card
#print axioms Lumii.PlaneCut.Wall.stop_node
#print axioms Lumii.PlaneCut.Wall.breaks_card
#print axioms Lumii.PlaneCut.Wall.arc_frontier
#print axioms Lumii.PlaneCut.Wall.arcs_card
#print axioms Lumii.PlaneCut.Wall.children_iff
#print axioms Lumii.PlaneCut.Wall.verticals_iff
#print axioms Lumii.PlaneCut.Wall.curves_iff
#print axioms Lumii.PlaneCut.Wall.level_rim
#print axioms Lumii.PlaneCut.Wall.contact_vertex
#print axioms Lumii.PlaneCut.Wall.sampled_cut
#print axioms Lumii.PlaneCut.Wall.partition
#print axioms Lumii.PlaneCut.Wall.output_count
#print axioms Lumii.PlaneCut.Wall.drawing_count
#print axioms Lumii.PlaneCut.Wall.drawing_total
#print axioms Lumii.PlaneCut.Wall.draws
#print axioms Lumii.PlaneCut.Stopped.builds
#print axioms Lumii.PlaneCut.Stopped.solve_spec
#print axioms Lumii.PlaneCut.Stopped.indexed_spec
#print axioms Lumii.PlaneCut.Stopped.root_splits
#print axioms Lumii.PlaneCut.Stopped.check_budget
#print axioms Lumii.PlaneCut.Stopped.mask_budget
#print axioms Lumii.PlaneCut.Sort.run_spec
#print axioms Lumii.PlaneCut.Sort.ordered_spec
#print axioms Lumii.PlaneCut.Sort.event_spec
#print axioms Lumii.PlaneCut.Sort.buffers_le
#print axioms Lumii.PlaneCut.Sort.local_bound
#print axioms Lumii.PlaneCut.Sort.jobs_le
#print axioms Lumii.PlaneCut.Sort.waiting_le
#print axioms Lumii.PlaneCut.Reduce.streamedCounted_spec
#print axioms Lumii.PlaneCut.Reduce.estimate_arithmetic
#print axioms Lumii.PlaneCut.Reduce.countedRetain_spec
#print axioms Lumii.PlaneCut.Reduce.Catalogue.meteredCompress_spec
#print axioms Lumii.PlaneCut.Stopped.counters
#print axioms Lumii.PlaneCut.Trace.erase_delta
#print axioms Lumii.PlaneCut.Trace.Recipe.list_pivot
#print axioms Lumii.PlaneCut.Trace.Recipe.ticks_le
#print axioms Lumii.PlaneCut.Trace.Recipe.work_le
#print axioms Lumii.PlaneCut.Trace.filter_eq_of_support_eq
#print axioms Lumii.PlaneCut.Trace.unique_spec
#print axioms Lumii.PlaneCut.Trace.Recipe.material_le
#print axioms Lumii.PlaneCut.Trace.Patterns.materialize_spec
#print axioms Lumii.PlaneCut.Reduce.Table.trial_eq_estimate
#print axioms Lumii.PlaneCut.Reduce.Table.loop_eq_retain
#print axioms Lumii.PlaneCut.Reduce.Table.loop_charge_le
#print axioms Lumii.PlaneCut.Trace.Patterns.request_bound
#print axioms Lumii.PlaneCut.Trace.table_spec
#print axioms Lumii.PlaneCut.Reduce.Machine.shorten_eq
#print axioms Lumii.PlaneCut.Reduce.Machine.run_spec
#print axioms Lumii.PlaneCut.Reduce.Machine.charges
#print axioms Lumii.PlaneCut.Reduce.Machine.sketch_eq
#print axioms Lumii.PlaneCut.Reduce.Machine.profile
#print axioms Lumii.PlaneCut.Trapezoid.runTally_eq
#print axioms Lumii.PlaneCut.Input.group_keys_nodup
#print axioms Lumii.PlaneCut.Input.group_tests_le
#print axioms Lumii.PlaneCut.Input.group_rows_lookup
#print axioms Lumii.PlaneCut.Input.groupReserve_le
#print axioms Lumii.PlaneCut.Input.stoppedRows_eq_indexed
#print axioms Lumii.PlaneCut.Input.Block.Agrees.score
#print axioms Lumii.PlaneCut.Input.Block.Agrees.scan
#print axioms Lumii.PlaneCut.Input.Block.search_spec
#print axioms Lumii.PlaneCut.Input.Block.boundary_spec
#print axioms Lumii.PlaneCut.Sweep.coalesce_eq_of_sorted_perm
#print axioms Lumii.PlaneCut.Sweep.batch_spec
#print axioms Lumii.PlaneCut.Sweep.stream_spec
#print axioms Lumii.PlaneCut.Sweep.start_reindex
#print axioms Lumii.PlaneCut.Input.Block.leaf_spec
#print axioms Lumii.PlaneCut.Input.Block.padSorted_spec
#print axioms Lumii.PlaneCut.Program.builds
#print axioms Lumii.PlaneCut.Program.stage_spec
#print axioms Lumii.PlaneCut.Program.local_bound
#print axioms Lumii.PlaneCut.Program.ledger
#print axioms Lumii.PlaneCut.Program.walk_spec
#print axioms Lumii.PlaneCut.Program.root_spec
#print axioms Lumii.PlaneCut.Program.execute_spec
#print axioms Lumii.PlaneCut.Program.execute_perm
#print axioms Lumii.PlaneCut.Stopped.execute_indexed
#print axioms Lumii.PlaneCut.Stopped.execute_spec
#print axioms Lumii.PlaneCut.Stopped.execute_perm
#print axioms Lumii.PlaneCut.Reduce.Table.pickRows_eq
#print axioms Lumii.PlaneCut.Reduce.Table.bestKey_spec
#print axioms Lumii.PlaneCut.Reduce.Table.draws_spec
#print axioms Lumii.PlaneCut.Reduce.Table.select_eq
#print axioms Lumii.PlaneCut.Reduce.Table.select_le
#print axioms Lumii.PlaneCut.Reduce.Machine.chooseRows_spec
#print axioms Lumii.PlaneCut.Wall.scanSize_le
#print axioms Lumii.PlaneCut.Direct.pair_spec
#print axioms Lumii.PlaneCut.Direct.wall_spec
#print axioms Lumii.PlaneCut.Direct.arc_spec
#print axioms Lumii.PlaneCut.Direct.Segment.hits_spec
#print axioms Lumii.PlaneCut.Direct.cuts_spec
#print axioms Lumii.PlaneCut.Ram.Expr.run_code
#print axioms Lumii.PlaneCut.Ram.Expr.prefix_bound
#print axioms Lumii.PlaneCut.Ram.Expr.compute_eq
#print axioms Lumii.PlaneCut.Ram.Expr.code_length
#print axioms Lumii.PlaneCut.Ram.rowWords_injective
#print axioms Lumii.PlaneCut.Ram.pay_eq
#print axioms Lumii.PlaneCut.Ram.pay_stack
#print axioms Lumii.PlaneCut.Ram.Conflict.test_size
#print axioms Lumii.PlaneCut.Ram.Conflict.check_iff
#print axioms Lumii.PlaneCut.Ram.Conflict.check_stack
#print axioms Lumii.PlaneCut.Ram.pay_size
#print axioms Lumii.PlaneCut.Ram.Expr.peak_spec
#print axioms Lumii.PlaneCut.Ram.pay_peak
#print axioms Lumii.PlaneCut.Ram.Conflict.test_peak
#print axioms Lumii.PlaneCut.Ram.Conflict.probe_eq
#print axioms Lumii.PlaneCut.Ram.Conflict.member_iff
#print axioms Lumii.PlaneCut.Ram.Conflict.probe_cost
#print axioms Lumii.PlaneCut.Ram.Conflict.member_cost
#print axioms Lumii.PlaneCut.Ram.cellWords_injective
#print axioms Lumii.PlaneCut.Ram.cutWords_injective
#print axioms Lumii.PlaneCut.Ram.flatten_length
#print axioms Lumii.PlaneCut.Ram.flatten_injective
#print axioms Lumii.PlaneCut.Ram.Pair.contacts_eq
#print axioms Lumii.PlaneCut.Ram.Pair.work_eq
#print axioms Lumii.PlaneCut.Ram.Edge.wall_eq
#print axioms Lumii.PlaneCut.Ram.Edge.ordinate_eq
#print axioms Lumii.PlaneCut.Ram.Edge.accept_eq
#print axioms Lumii.PlaneCut.Ram.Edge.wallWork_eq
#print axioms Lumii.PlaneCut.Ram.Edge.ordinateWork_eq
#print axioms Lumii.PlaneCut.Ram.Edge.acceptWork_eq
#print axioms Lumii.PlaneCut.Ram.mark_eq
#print axioms Lumii.PlaneCut.Ram.mark_size
#print axioms Lumii.PlaneCut.Ram.hits_eq
#print axioms Lumii.PlaneCut.Ram.path_eq
#print axioms Lumii.PlaneCut.Ram.contact_le
#print axioms Lumii.PlaneCut.Ram.contactCap_eq
#print axioms Lumii.PlaneCut.Ram.scalar_peaks
#print axioms Lumii.PlaneCut.Ram.Expr.val_plug
#print axioms Lumii.PlaneCut.Ram.Expr.relabel
#print axioms Lumii.PlaneCut.Ram.Bundle.run_spec
#print axioms Lumii.PlaneCut.Ram.Bundle.code_length
#print axioms Lumii.PlaneCut.Ram.Bundle.prefix_spec
#print axioms Lumii.PlaneCut.Ram.run_iterate
#print axioms Lumii.PlaneCut.Control.Trip.refine
#print axioms Lumii.PlaneCut.Control.Trip.extend
#print axioms Lumii.PlaneCut.Control.flow_spec
#print axioms Lumii.PlaneCut.Control.execute_spec
#print axioms Lumii.PlaneCut.Control.encode_length
#print axioms Lumii.PlaneCut.Control.encode_injective
#print axioms Lumii.PlaneCut.Control.CPU.words_injective
#print axioms Lumii.PlaneCut.Control.CPU.read_spec
#print axioms Lumii.PlaneCut.Control.CPU.cycle_spec
#print axioms Lumii.PlaneCut.Control.CPU.no_start
#print axioms Lumii.PlaneCut.Control.CPU.execute
#print axioms Lumii.PlaneCut.Control.Boot.same_iff
#print axioms Lumii.PlaneCut.Control.Boot.radius_eq
#print axioms Lumii.PlaneCut.Control.Boot.extent_cost
#print axioms Lumii.PlaneCut.Control.Boot.group_spec
#print axioms Lumii.PlaneCut.Control.Boot.initialize_spec
#print axioms Lumii.PlaneCut.Control.Boot.words_injective
#print axioms Lumii.PlaneCut.Control.Boot.words_length
#print axioms Lumii.PlaneCut.Control.Boot.no_start
#print axioms Lumii.PlaneCut.Control.Boot.execute
#print axioms Lumii.PlaneCut.Control.Banks.locality
#print axioms Lumii.PlaneCut.Control.Banks.restore_spec
#print axioms Lumii.PlaneCut.Control.Banks.read_spec
#print axioms Lumii.PlaneCut.Control.Banks.scan_spec
#print axioms Lumii.PlaneCut.Control.Account.calls_le
#print axioms Lumii.PlaneCut.Control.Account.run_le
#print axioms Lumii.PlaneCut.Stopped.Reaches.steps
#print axioms Lumii.PlaneCut.Stopped.cpu_spec
#print axioms Lumii.PlaneCut.Stopped.cpu_indexed
#print axioms Lumii.PlaneCut.Ram.Store.start_width
#print axioms Lumii.PlaneCut.Ram.Device.output_fixed
#print axioms Lumii.PlaneCut.Ram.Device.segment
#print axioms Lumii.PlaneCut.Ram.Device.child_program
#print axioms Lumii.PlaneCut.Ram.Device.Fits.line
#print axioms Lumii.PlaneCut.Ram.Device.step_width
#print axioms Lumii.PlaneCut.Ram.Device.iterate_width
#print axioms Lumii.PlaneCut.Ram.Device.trip_above
#print axioms Lumii.PlaneCut.Ram.Scan.code_length
#print axioms Lumii.PlaneCut.Ram.Group.code_length
#print axioms Lumii.PlaneCut.Ram.Group.diff_iff
#print axioms Lumii.PlaneCut.Ram.Scan.scan_spec
#print axioms Lumii.PlaneCut.Ram.Scan.child_length
#print axioms Lumii.PlaneCut.Ram.Scan.child_trip
#print axioms Lumii.PlaneCut.Ram.Group.group_trip
#print axioms Lumii.PlaneCut.Ram.Group.group_spec
#print axioms Lumii.PlaneCut.Ram.Bounds.bounds_trip
#print axioms Lumii.PlaneCut.Ram.Scale.code_length
#print axioms Lumii.PlaneCut.Ram.Scale.scale_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.startup_length
#print axioms Lumii.PlaneCut.Ram.Dfs.grouped_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.startup_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.leaf_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.dispatch_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.Visit.finish_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.Visit.next_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.return_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.exit_eq
#print axioms Lumii.PlaneCut.Ram.Dfs.link_length
#print axioms Lumii.PlaneCut.Ram.Dfs.link_spec
#print axioms Lumii.PlaneCut.Ram.Dfs.Eligible.root
#print axioms Lumii.PlaneCut.Ram.Dfs.Eligible.leaf
#print axioms Lumii.PlaneCut.Ram.Dfs.Eligible.carry
#print axioms Lumii.PlaneCut.Ram.Dfs.Eligible.child
#print axioms Lumii.PlaneCut.Ram.Dfs.siblings
#print axioms Lumii.PlaneCut.Ram.Wide.emit_eq
#print axioms Lumii.PlaneCut.Ram.Wide.emit_prefix
#print axioms Lumii.PlaneCut.Ram.Leaf.covers_raw
#print axioms Lumii.PlaneCut.Ram.Leaf.covers_gate
#print axioms Lumii.PlaneCut.Ram.Leaf.total_val
#print axioms Lumii.PlaneCut.Ram.Leaf.winner_eq
#print axioms Lumii.PlaneCut.Ram.Leaf.circuit_eq
#print axioms Lumii.PlaneCut.Ram.Leaf.solve_eq
#print axioms Lumii.PlaneCut.Ram.Leaf.code_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.walk_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.run
#print axioms Lumii.PlaneCut.Ram.Dfs.grouped_run
#print axioms Lumii.PlaneCut.Ram.Dfs.linked
#print axioms Lumii.PlaneCut.Ram.Dfs.machine_indexed
#print axioms Lumii.PlaneCut.Ram.Dfs.base_indexed
#print axioms Lumii.PlaneCut.Ram.Rewrite.gather_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.scatter_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.emit_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.erase_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.guard_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.Tree.code_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.Rule.code_eq
#print axioms Lumii.PlaneCut.Ram.Rewrite.code_length
#print axioms Lumii.PlaneCut.Ram.Rewrite.compile
#print axioms Lumii.PlaneCut.Ram.Part.Runs.join
#print axioms Lumii.PlaneCut.Ram.Part.local_run
#print axioms Lumii.PlaneCut.Ram.Part.line_run
#print axioms Lumii.PlaneCut.Ram.Part.next
#print axioms Lumii.PlaneCut.Ram.Part.succ_times
#print axioms Lumii.PlaneCut.Ram.Part.pass_run
#print axioms Lumii.PlaneCut.Ram.TapeSort.split_run
#print axioms Lumii.PlaneCut.Ram.TapeSort.unpack_run
#print axioms Lumii.PlaneCut.Ram.TapeSort.merge_run
#print axioms Lumii.PlaneCut.Ram.TapeSort.bill_split
#print axioms Lumii.PlaneCut.Ram.TapeSort.halves
#print axioms Lumii.PlaneCut.Ram.TapeSort.key_computes
#print axioms Lumii.PlaneCut.Ram.TapeSort.event_computes
#print axioms Lumii.PlaneCut.Ram.TapeSort.keys_eq
#print axioms Lumii.PlaneCut.Ram.TapeSort.sorts
#print axioms Lumii.PlaneCut.Ram.TapeSort.sort_run
#print axioms Lumii.PlaneCut.Ram.TapeSort.keys_run
#print axioms Lumii.PlaneCut.Ram.TapeSort.events_run
#print axioms Lumii.PlaneCut.Ram.Pad.count_run
#print axioms Lumii.PlaneCut.Ram.Pad.project_run
#print axioms Lumii.PlaneCut.Ram.Pad.compact_run
#print axioms Lumii.PlaneCut.Ram.Pad.pour_run
#print axioms Lumii.PlaneCut.Ram.Pad.power_run
#print axioms Lumii.PlaneCut.Ram.Pad.copy_run
#print axioms Lumii.PlaneCut.Ram.Pad.extend_run
#print axioms Lumii.PlaneCut.Ram.Pad.prepare_run
#print axioms Lumii.PlaneCut.Ram.Pad.run
#print axioms Lumii.PlaneCut.Ram.Dfs.front_trip
#print axioms Lumii.PlaneCut.Ram.Dfs.front_floors
#print axioms Lumii.PlaneCut.Ram.Dfs.AfterPad.split
#print axioms Lumii.PlaneCut.Ram.Dfs.padded_indexed
#print axioms Lumii.PlaneCut.Ram.Events.slots_eq
#print axioms Lumii.PlaneCut.Ram.Events.xAt_eq
#print axioms Lumii.PlaneCut.Ram.Events.yAt_eq
#print axioms Lumii.PlaneCut.Ram.Events.payAt_eq
#print axioms Lumii.PlaneCut.Ram.Events.raw_bound
#print axioms Lumii.PlaneCut.Ram.Events.emit_row
#print axioms Lumii.PlaneCut.Ram.Events.reverse_run
#print axioms Lumii.PlaneCut.Ram.Events.generate_run
#print axioms Lumii.PlaneCut.Ram.Events.produce_run
#print axioms Lumii.PlaneCut.Ram.Events.order_run
#print axioms Lumii.PlaneCut.Ram.Events.pack_filled
#print axioms Lumii.PlaneCut.Ram.Events.bucket_bound
#print axioms Lumii.PlaneCut.Ram.Events.stream_eq
#print axioms Lumii.PlaneCut.Ram.Events.turn_run
#print axioms Lumii.PlaneCut.Ram.Events.pack_run
#print axioms Lumii.PlaneCut.Ram.Events.initial_run
#print axioms Lumii.PlaneCut.Ram.Events.delta_run
#print axioms Lumii.PlaneCut.Ram.Events.process_run
#print axioms Lumii.PlaneCut.Ram.Events.finish_run
#print axioms Lumii.PlaneCut.Ram.Events.arrange_run
#print axioms Lumii.PlaneCut.Ram.Events.scan_run
#print axioms Lumii.PlaneCut.Ram.Events.edge_run
#print axioms Lumii.PlaneCut.Ram.Events.vertex_run
#print axioms Lumii.PlaneCut.Ram.Part.choose_run
#print axioms Lumii.PlaneCut.Ram.Boundary.dispatch_eval
#print axioms Lumii.PlaneCut.Ram.Boundary.select_run
#print axioms Lumii.PlaneCut.Ram.Boundary.step_run
#print axioms Lumii.PlaneCut.Ram.Boundary.fold_run
#print axioms Lumii.PlaneCut.Ram.Boundary.restore_run
#print axioms Lumii.PlaneCut.Ram.Boundary.enqueue_run
#print axioms Lumii.PlaneCut.Ram.Boundary.schedule_run
#print axioms Lumii.PlaneCut.Ram.Boundary.run
#print axioms Lumii.PlaneCut.Ram.Dfs.drawn_run
#print axioms Lumii.PlaneCut.Ram.Dfs.MakesDrawing.afterPad
#print axioms Lumii.PlaneCut.Ram.Part.Laps.join
#print axioms Lumii.PlaneCut.Ram.Part.lap
#print axioms Lumii.PlaneCut.Ram.Compress.half_length
#print axioms Lumii.PlaneCut.Ram.Compress.merge_length
#print axioms Lumii.PlaneCut.Ram.Compress.setup_run
#print axioms Lumii.PlaneCut.Ram.Compress.park_run
#print axioms Lumii.PlaneCut.Ram.Compress.recover_run
#print axioms Lumii.PlaneCut.Ram.Compress.control_entry
#print axioms Lumii.PlaneCut.Ram.Compress.control_park
#print axioms Lumii.PlaneCut.Ram.Compress.control_halve
#print axioms Lumii.PlaneCut.Ram.Compress.descend
#print axioms Lumii.PlaneCut.Ram.Compress.suspend
#print axioms Lumii.PlaneCut.Ram.Compress.combine
#print axioms Lumii.PlaneCut.Ram.Compress.merge_laps
#print axioms Lumii.PlaneCut.Ram.Compress.merge_run
#print axioms Lumii.PlaneCut.Ram.Compress.trim_run
#print axioms Lumii.PlaneCut.Ram.Compress.run
#print axioms Lumii.PlaneCut.Ram.Dfs.summary_spec
#print axioms Lumii.PlaneCut.Ram.Dfs.summary_floors
#print axioms Lumii.PlaneCut.Ram.Dfs.Plots.produce
#print axioms Lumii.PlaneCut.Ram.Dfs.Plots.afterPad
#print axioms Lumii.PlaneCut.Ram.Dfs.refined_indexed
#print axioms Lumii.PlaneCut.Ram.Halve.pascal_run
#print axioms Lumii.PlaneCut.Ram.Halve.radix_bound
#print axioms Lumii.PlaneCut.Ram.Halve.head_eq
#print axioms Lumii.PlaneCut.Ram.Halve.tail_eq
#print axioms Lumii.PlaneCut.Ram.Halve.mixed_eq
#print axioms Lumii.PlaneCut.Ram.Halve.decode_run
#print axioms Lumii.PlaneCut.Ram.Halve.oneRow_run
#print axioms Lumii.PlaneCut.Ram.Halve.both_run
#print axioms Lumii.PlaneCut.Ram.Halve.commit_run
#print axioms Lumii.PlaneCut.Ram.Halve.keep_run
#print axioms Lumii.PlaneCut.Ram.Halve.vote_run
#print axioms Lumii.PlaneCut.Ram.Halve.loop_step
#print axioms Lumii.PlaneCut.Ram.Halve.out_length
#print axioms Lumii.PlaneCut.Ram.Halve.rounds_run
#print axioms Lumii.PlaneCut.Ram.Halve.release_run
#print axioms Lumii.PlaneCut.Ram.Halve.prepared_run
#print axioms Lumii.PlaneCut.Ram.Halve.table_count
#print axioms Lumii.PlaneCut.Ram.Halve.half_eq
#print axioms Lumii.PlaneCut.Ram.Halve.BuildsRows.halves
#print axioms Lumii.PlaneCut.Ram.Masks.binary_iff
#print axioms Lumii.PlaneCut.Ram.Masks.code_filter
#print axioms Lumii.PlaneCut.Ram.Masks.code_iff
#print axioms Lumii.PlaneCut.Ram.Masks.partial_cons
#print axioms Lumii.PlaneCut.Ram.Masks.restore_run
#print axioms Lumii.PlaneCut.Ram.Masks.strip_run
#print axioms Lumii.PlaneCut.Ram.Masks.seek_run
#print axioms Lumii.PlaneCut.Ram.Masks.member_run
#print axioms Lumii.PlaneCut.Ram.Masks.insert_run
#print axioms Lumii.PlaneCut.Ram.Masks.dedup_laps
#print axioms Lumii.PlaneCut.Ram.Masks.dedup_run
#print axioms Lumii.PlaneCut.Ram.Masks.normalize_run
#print axioms Lumii.PlaneCut.Ram.Generator.Scalar.reindex
#print axioms Lumii.PlaneCut.Ram.Generator.Slot.scalar
#print axioms Lumii.PlaneCut.Ram.Generator.Readable.tests
#print axioms Lumii.PlaneCut.Ram.Generator.duplicate_run
#print axioms Lumii.PlaneCut.Ram.Generator.iterate_run
#print axioms Lumii.PlaneCut.Ram.Generator.Feasible.each
#print axioms Lumii.PlaneCut.Ram.Generator.Lists.product
#print axioms Lumii.PlaneCut.Ram.Generator.Lists.bindKeys
#print axioms Lumii.PlaneCut.Ram.Generator.reversePairs_run
#print axioms Lumii.PlaneCut.Ram.Generator.applyPair_run
#print axioms Lumii.PlaneCut.Ram.Generator.Tests.singleton
#print axioms Lumii.PlaneCut.Ram.Generator.list_recipe
#print axioms Lumii.PlaneCut.Ram.Generator.raw
#print axioms Lumii.PlaneCut.Ram.Generator.tables_run
#print axioms Lumii.PlaneCut.Ram.Generator.finish_eq
#print axioms Lumii.PlaneCut.Ram.Generator.builds
#print axioms Lumii.PlaneCut.Ram.Generator.initializer
#print axioms Lumii.PlaneCut.Ram.Generator.halver
#print axioms Lumii.PlaneCut.Ram.Generator.compression
#print axioms Lumii.PlaneCut.Ram.Local.Patches.cover
#print axioms Lumii.PlaneCut.Ram.Local.tree
#print axioms Lumii.PlaneCut.Ram.Local.Number.le
#print axioms Lumii.PlaneCut.Ram.Local.Series.foldl
#print axioms Lumii.PlaneCut.Ram.Local.Bunch.product
#print axioms Lumii.PlaneCut.Ram.Local.Series.dedup
#print axioms Lumii.PlaneCut.Ram.Local.Region.mem
#print axioms Lumii.PlaneCut.Ram.Local.Region.meets
#print axioms Lumii.PlaneCut.Ram.Local.Region.columns
#print axioms Lumii.PlaneCut.Ram.Local.Region.walls
#print axioms Lumii.PlaneCut.Ram.Local.Region.faces
#print axioms Lumii.PlaneCut.Ram.Local.Bunch.sorted
#print axioms Lumii.PlaneCut.Ram.Local.Bunch.records
#print axioms Lumii.PlaneCut.Ram.Local.Bunch.emitWords
#print axioms Lumii.PlaneCut.Ram.Local.Region.cuts
#print axioms Lumii.PlaneCut.Ram.Local.Region.children
#print axioms Lumii.PlaneCut.Ram.Local.finish
#print axioms Lumii.PlaneCut.Ram.Local.potential
#print axioms Lumii.PlaneCut.Ram.Local.select
#print axioms Lumii.PlaneCut.Ram.Local.transaction_part
#print axioms Lumii.PlaneCut.Ram.Local.dispatch
#print axioms Lumii.PlaneCut.Ram.Local.decoded
#print axioms Lumii.PlaneCut.Ram.Local.chosen
#print axioms Lumii.PlaneCut.Ram.Local.output
#print axioms Lumii.PlaneCut.Ram.Local.fixed
#print axioms Lumii.PlaneCut.Ram.Local.plotter
#print axioms Lumii.PlaneCut.Ram.Dfs.plots
#print axioms Lumii.PlaneCut.Ram.Dfs.Plots.complete
#print axioms Lumii.PlaneCut.Ram.Dfs.fixed_indexed
#print axioms Lumii.PlaneCut.Ram.Dfs.complete
#print axioms Lumii.PlaneCut.Ram.Dfs.solver_linked
#print axioms Lumii.PlaneCut.Ram.Dfs.solver_run
#print axioms Lumii.PlaneCut.Ram.Dfs.grouped_spec
#print axioms Lumii.PlaneCut.Ram.Dfs.solver_spec
#print axioms Lumii.PlaneCut.Ram.Dfs.solver_indexed
#check Lumii.PlaneCut.Ram.Dfs.quadratic_indexed
#print axioms Lumii.PlaneCut.Ram.Dfs.quadratic_indexed
#print axioms Lumii.PlaneCut.Ram.Device.prepend_fits
#print axioms Lumii.PlaneCut.Ram.Device.prepend_iterate
#print axioms Lumii.PlaneCut.Ram.Device.prepend_output
#print axioms Lumii.PlaneCut.Ram.Device.moved_width
#print axioms Lumii.PlaneCut.Ram.Radius.code_length
#print axioms Lumii.PlaneCut.Ram.Radius.pass
#print axioms Lumii.PlaneCut.Ram.Radius.empty
#print axioms Lumii.PlaneCut.Ram.Radius.depth_eq
#print axioms Lumii.PlaneCut.Ram.Radius.indexed
#check Lumii.PlaneCut.Ram.closed_planar_depth
#print axioms Lumii.PlaneCut.Ram.closed_planar_depth
#print axioms Lumii.PlaneCut.Ram.Dfs.root_split
#print axioms Lumii.PlaneCut.Ram.Dfs.grouped_split
#print axioms Lumii.PlaneCut.Ram.Radius.root_split
#print axioms Lumii.PlaneCut.Ram.Fast.collapse_sum
#print axioms Lumii.PlaneCut.Ram.Fast.collapse_distinct
#print axioms Lumii.PlaneCut.Ram.Fast.block_spec
#print axioms Lumii.PlaneCut.Ram.Fast.sort_run
#print axioms Lumii.PlaneCut.Ram.Fast.collapse_run
#print axioms Lumii.PlaneCut.Ram.Fast.group_run
#print axioms Lumii.PlaneCut.Ram.Fast.prefix_trip
#check Lumii.PlaneCut.Ram.Fast.handoff
#print axioms Lumii.PlaneCut.Ram.Fast.handoff
#print axioms Lumii.PlaneCut.Ram.Fast.run
#print axioms Lumii.PlaneCut.Ram.Fast.empty
#check Lumii.PlaneCut.Ram.Fast.indexed
#print axioms Lumii.PlaneCut.Ram.Fast.indexed
#print axioms Lumii.PlaneCut.Ram.Fast.root_split
#print axioms Lumii.PlaneCut.Ram.Fast.support_count
#check Lumii.PlaneCut.Ram.grouped_planar_depth
#print axioms Lumii.PlaneCut.Ram.grouped_planar_depth
#print axioms Lumii.PlaneCut.Stopped.compiled_eq
#print axioms Lumii.PlaneCut.Stopped.profile_spec
#print axioms Lumii.PlaneCut.Stopped.measure_spec
#print axioms Lumii.SplitSchedule.seed_potential
#print axioms Lumii.SplitSchedule.single_component_seed_guard
#print axioms Lumii.TraversalCounts.decode_surjective
#print axioms Lumii.TraversalCounts.Word.length_decode
#print axioms Lumii.TraversalCounts.witnessedCount_eq
#print axioms Lumii.TraversalCounts.Word.essentialL_eq_witnessedCount
#print axioms Lumii.TraversalCounts.Word.essentialR_eq_witnessedCount
#print axioms Lumii.TraversalCounts.Word.concave_le_essential_add
#print axioms Lumii.TraversalCounts.Word.rawLength_le_convex_add_concave
#print axioms Lumii.TraversalCounts.Word.rawLength_le_essential_add
#print axioms Lumii.TraversalCounts.sum_rawLength_le_essential_add

#check Lumii.Facet.region_eq_connectedComponentIn
#check Lumii.Facet.radial_bijOn
#print axioms Lumii.Facet.region_subset_closedRegion
#print axioms Lumii.Facet.region_subset_complement
#print axioms Lumii.Facet.zero_mem_region
#print axioms Lumii.Facet.smul_mem_region
#print axioms Lumii.Facet.starConvex_region
#print axioms Lumii.Facet.region_eq_connectedComponentIn
#print axioms Lumii.Facet.isClosed_closedRegion
#print axioms Lumii.Facet.closedRegion_eq_closure
#print axioms Lumii.Facet.isOpen_region
#print axioms Lumii.Facet.frontier_region
#print axioms Lumii.Facet.mem_frontier_iff
#print axioms Lumii.Facet.frontier_ne_zero
#print axioms Lumii.Facet.continuousOn_radial
#print axioms Lumii.Facet.radial_bijOn

#check Lumii.Facet.at_most_five
#print axioms Lumii.Facet.at_most_five

#check Lumii.Facet.added_cap_separation
#check Lumii.Facet.anchors_iff
#print axioms Lumii.Facet.pt_zero
#print axioms Lumii.Facet.pt_one
#print axioms Lumii.Facet.off_norm_sq_gt_two
#print axioms Lumii.Facet.off_norm_lt_two
#print axioms Lumii.Facet.peripheral_dist_gt_two
#print axioms Lumii.Facet.added_cap_coord_bounds
#print axioms Lumii.Facet.added_cap_separation
#print axioms Lumii.Facet.off_poles_outside
#print axioms Lumii.Facet.exposed_rim_point
#print axioms Lumii.Facet.anchor_coord_zero
#print axioms Lumii.Facet.antipode_inside_peripheral_zero
#print axioms Lumii.Facet.anchors_iff

#check Lumii.Facet.ray_image
#check Lumii.Facet.base_image
#print axioms Lumii.Facet.norm_ray
#print axioms Lumii.Facet.continuous_ray
#print axioms Lumii.Facet.ray_injective
#print axioms Lumii.Facet.ray_clockwise
#print axioms Lumii.Facet.span_pos
#print axioms Lumii.Facet.ray_image
#print axioms Lumii.Facet.ray_image_open
#print axioms Lumii.Facet.ray_start
#print axioms Lumii.Facet.ray_finish
#print axioms Lumii.Facet.added_iff
#print axioms Lumii.Facet.added_strict_iff
#print axioms Lumii.Facet.anchor_spec
#print axioms Lumii.Facet.base_image
#print axioms Lumii.Facet.base_start
#print axioms Lumii.Facet.base_finish

#check Lumii.Facet.radial_homeomorphic
#check Lumii.Facet.liftRay_support
#print axioms Lumii.Facet.boundary_closed
#print axioms Lumii.Facet.boundary_unit
#print axioms Lumii.Facet.boundary_compact
#print axioms Lumii.Facet.liftRay_mem
#print axioms Lumii.Facet.radial_liftRay
#print axioms Lumii.Facet.liftRay_radial
#print axioms Lumii.Facet.radial_homeomorphic
#print axioms Lumii.Facet.continuousOn_liftRay
#print axioms Lumii.Facet.directions_disjoint
#print axioms Lumii.Facet.liftRay_central
#print axioms Lumii.Facet.liftRay_support

#check Lumii.Facet.five_components
#check Lumii.Facet.component_bound
#print axioms Lumii.Facet.strict_bounded
#print axioms Lumii.Facet.peripheral_bot
#print axioms Lumii.Facet.five_components
#print axioms Lumii.Facet.component_bound
#print axioms Lumii.Facet.three_f_edges

#check Lumii.Facet.peripheral_interval
#print axioms Lumii.Facet.peripheral_interval
#print axioms Lumii.Facet.peripheral_supports_disjoint

#check Lumii.Facet.right_walk
#check Lumii.Facet.right_base
#print axioms Lumii.Facet.one_add_mul_pos_of_near
#print axioms Lumii.Facet.RightInward.at_end
#print axioms Lumii.Facet.right_walk
#print axioms Lumii.Facet.right_base

#check Lumii.Facet.walk_union_baseWalk
#check Lumii.Facet.baseWalk_image
#check Lumii.Facet.walk_image_open
#print axioms Lumii.Facet.continuous_walk
#print axioms Lumii.Facet.continuous_baseWalk
#print axioms Lumii.Facet.walk_injective
#print axioms Lumii.Facet.baseWalk_injective
#print axioms Lumii.Facet.walk_mem
#print axioms Lumii.Facet.baseWalk_mem
#print axioms Lumii.Facet.walk_bounded
#print axioms Lumii.Facet.walk_start
#print axioms Lumii.Facet.walk_finish
#print axioms Lumii.Facet.baseWalk_start
#print axioms Lumii.Facet.baseWalk_finish
#print axioms Lumii.Facet.baseWalk_endpoints
#print axioms Lumii.Facet.walk_union_baseWalk
#print axioms Lumii.Facet.baseWalk_image
#print axioms Lumii.Facet.walk_image_open
#print axioms Lumii.Facet.baseWalk_dist
#print axioms Lumii.Facet.baseWalk_norm_lt
#print axioms Lumii.Facet.baseWalk_avoids_peripheral
#print axioms Lumii.Facet.baseWalk_avoids_poles

#check Lumii.BallSections.sections_suffice
#print axioms Lumii.BallSections.exists_tight_ballWeight_max
#print axioms Lumii.BallSections.dist_eq_of_mem_affineSpan
#print axioms Lumii.BallSections.exists_new_tight_site
#print axioms Lumii.BallSections.isPreconnected_ballSection
#print axioms Lumii.BallSections.dist_le_iff_inner
#print axioms Lumii.BallSections.ballSection_caps
#print axioms Lumii.BallSections.sections_suffice

#check Lumii.CapTransfer.cap_solver_from_planar_solver
#print axioms Lumii.CapTransfer.capWeight_planarCaps_lift
#print axioms Lumii.CapTransfer.capWeight_planarCaps_north
#print axioms Lumii.CapTransfer.circleScore_planarPointOfCap
#print axioms Lumii.CapTransfer.planar_max_of_cap_max
#print axioms Lumii.CapTransfer.planar_solver_from_cap_solver
#print axioms Lumii.CapTransfer.capWeight_decomp
#print axioms Lumii.CapTransfer.capWeight_lift_eq
#print axioms Lumii.CapTransfer.secondPlanar_mem_tipPoints
#print axioms Lumii.CapTransfer.secondPlanar_tip_max
#print axioms Lumii.CapTransfer.solveAdmissible_spec
#print axioms Lumii.CapTransfer.cap_solver_from_planar_solver
#print axioms Lumii.CapTransfer.card_secondIndex_le_two_mul
#print axioms Lumii.CapTransfer.card_regIndex_le_two_mul
#print axioms Lumii.CapTransfer.card_planarCapIndex

#check Lumii.WeightedPlacement.unit_ball_placement_result
#print axioms Lumii.WeightedPlacement.exists_last_section_maximizer
#print axioms Lumii.WeightedPlacement.weighted_placement_of_planar
#print axioms Lumii.WeightedPlacement.unit_ball_placement_D2
#print axioms Lumii.WeightedPlacement.unit_ball_placement_of_planar
#print axioms Lumii.WeightedPlacement.indexedPlanarSolve_spec
#print axioms Lumii.WeightedPlacement.unit_ball_placement_main
#print axioms Lumii.WeightedPlacement.unit_ball_placement_result

#check Lumii.MachineCircles.run_spec
#print axioms Lumii.MachineCircles.run_spec
#print axioms Lumii.MachineCircles.cost_le
#print axioms Lumii.MachineCircles.answer_eq

#check Lumii.WeightScript.plan_run
#print axioms Lumii.WeightScript.sweep_run
#print axioms Lumii.WeightScript.plan_run
#print axioms Lumii.WeightScript.plan_cost
#print axioms Lumii.WeightScript.rows_run
#print axioms Lumii.WeightScript.rows_cost

#check Lumii.Reduction.sphere_spec
#check Lumii.Reduction.place_spec
#check Lumii.Reduction.placement_schedule
#print axioms Lumii.Reduction.balls_frontier
#print axioms Lumii.Reduction.caps_frontier
#print axioms Lumii.Reduction.rim_onto
#print axioms Lumii.Reduction.rim_test
#print axioms Lumii.Reduction.balls_atSphere
#print axioms Lumii.Reduction.caps_atRim
#print axioms Lumii.Reduction.capBase_spec
#print axioms Lumii.Reduction.planeBase_spec
#print axioms Lumii.Reduction.sphere_spec
#print axioms Lumii.Reduction.place_spec
#print axioms Lumii.Reduction.Search.compile_exact
#print axioms Lumii.Reduction.Search.compile_cost
#print axioms Lumii.Reduction.placement_schedule

#check Lumii.Driver.compile
#check Lumii.Driver.answer_spec
#check Lumii.Driver.answer_schedule
#check Lumii.Driver.signed_ball_machine
#check Lumii.Driver.weighted_unit_ball_machine
#check Lumii.Driver.unit_ball_machine
#check Lumii.Driver.Consensus.translation_machine
#check Lumii.Driver.linear_reduction
#check Lumii.Driver.count_transfer
#check Lumii.Driver.speedup
#check Lumii.Driver.incidence_machine
#print axioms Lumii.Driver.call_run
#print axioms Lumii.Driver.clean_exit
#print axioms Lumii.Driver.Flow.machine
#print axioms Lumii.Driver.RunsOn.deterministic
#print axioms Lumii.Driver.compose
#print axioms Lumii.Driver.threshold
#print axioms Lumii.Driver.placementMachine
#print axioms Lumii.Driver.compile
#print axioms Lumii.Driver.answer_spec
#print axioms Lumii.Driver.answer_schedule
#print axioms Lumii.Driver.signed_ball_machine
#print axioms Lumii.Driver.weighted_unit_ball_machine
#print axioms Lumii.Driver.unit_ball_machine
#print axioms Lumii.Driver.Consensus.residual
#print axioms Lumii.Driver.Consensus.translation_machine
#print axioms Lumii.Driver.pair_rows
#print axioms Lumii.Driver.encoding_machine
#print axioms Lumii.Driver.encoded_count
#print axioms Lumii.Driver.linear_reduction
#print axioms Lumii.Driver.paired_optimal
#print axioms Lumii.Driver.covered_sorted
#print axioms Lumii.Driver.reduction_pipeline
#print axioms Lumii.Driver.count_transfer
#print axioms Lumii.Driver.speedup
#print axioms Lumii.Driver.incidence_machine
#check Lumii.Driver.scheduled_unit_ball_machine
#print axioms Lumii.Driver.scheduled_unit_ball_machine
#check Lumii.Driver.linear_unit_ball_machine
#print axioms Lumii.Driver.linear_unit_ball_machine

#check Lumii.Lens.rational_encoding
#check Lumii.Lens.degeneracy_iff
#check Lumii.Lens.labels_recover
#print axioms Lumii.Lens.bounded_coeff
#print axioms Lumii.Lens.scale_bounds
#print axioms Lumii.Lens.shift_avoids
#print axioms Lumii.Lens.witness_of_coeff
#print axioms Lumii.Lens.normal_bounds
#print axioms Lumii.Lens.newton_rate
#print axioms Lumii.Lens.lens_bounds
#print axioms Lumii.Lens.site_bounds
#print axioms Lumii.Lens.slab_det_eq_zero
#print axioms Lumii.Lens.slab_hyperplane
#print axioms Lumii.Lens.scoring
#print axioms Lumii.Lens.rational_encoding
#print axioms Lumii.Lens.degeneracy_iff
#print axioms Lumii.Lens.labels_recover
#check Lumii.Lens.site_height
#print axioms Lumii.Lens.site_height
#print axioms Lumii.Lens.labelled_site_height
#print axioms Lumii.Lens.list_site_height

#check Lumii.OneCall.single_query
#check Lumii.OneCall.answer_spec
#print axioms Lumii.OneCall.separated
#print axioms Lumii.OneCall.size
#print axioms Lumii.OneCall.cap_transfer
#print axioms Lumii.OneCall.sorted_spacing
#print axioms Lumii.OneCall.single_query
#print axioms Lumii.OneCall.answer_spec

#check Lumii.Tangent.transfer
#print axioms Lumii.Tangent.pair_le
#print axioms Lumii.Tangent.pair_beyond
#print axioms Lumii.Tangent.pair_exact
#print axioms Lumii.Tangent.copies_spec
#print axioms Lumii.Tangent.gap_spec
#print axioms Lumii.Tangent.radius_sep
#print axioms Lumii.Tangent.scale_spec
#print axioms Lumii.Tangent.original
#print axioms Lumii.Tangent.positive
#print axioms Lumii.Tangent.depth_eq
#print axioms Lumii.Tangent.hits_eq
#print axioms Lumii.Tangent.far
#print axioms Lumii.Tangent.under
#print axioms Lumii.Tangent.exact_at
#print axioms Lumii.Tangent.finite_spec
#print axioms Lumii.Tangent.pick_spec
#print axioms Lumii.Tangent.transfer

#check Lumii.Driver.query_link
#check Lumii.Driver.cap_oracle
#check Lumii.Driver.quadratic_cap_oracle
#check Lumii.Driver.reverse_link
#check Lumii.Driver.reverse_oracle
#print axioms Lumii.Driver.sortedGap
#print axioms Lumii.Driver.tangent_header
#print axioms Lumii.Driver.tangent_row
#print axioms Lumii.Driver.pair_perm
#print axioms Lumii.Driver.query_flow
#print axioms Lumii.Driver.query_decode
#print axioms Lumii.Driver.query_link
#print axioms Lumii.Driver.quadratic_oracle
#print axioms Lumii.Driver.cap_oracle
#print axioms Lumii.Driver.quadratic_cap_oracle
#print axioms Lumii.Driver.count_rows
#print axioms Lumii.Driver.reindex_rows
#print axioms Lumii.Driver.reindex_score
#print axioms Lumii.Driver.reverse_tape
#print axioms Lumii.Driver.reverse_decode
#print axioms Lumii.Driver.reverse_link
#print axioms Lumii.Driver.reverse_oracle

#check Lumii.Driver.CapOracle
#check Lumii.Driver.CircleOracle
#print Lumii.Driver.BudgetSolver
#check Lumii.Driver.cap_solver_transfer
#check Lumii.Driver.signed_transfer
#check Lumii.Driver.weighted_transfer
#check Lumii.Driver.unit_transfer
#check Lumii.Driver.circle_incidence
#print axioms Lumii.Driver.cycleWith
#print axioms Lumii.Driver.iterateWith
#print axioms Lumii.Driver.offersWith
#print axioms Lumii.Driver.countedCall
#print axioms Lumii.Driver.signed_lift
#print axioms Lumii.Driver.signed_project
#print axioms Lumii.Driver.cap_scan
#print axioms Lumii.Driver.ball_scan
#print axioms Lumii.Driver.capCall
#print axioms Lumii.Driver.liftedCall
#print axioms Lumii.Driver.sphereWith
#print axioms Lumii.Driver.placementWith
#print axioms Lumii.Driver.cap_solver_transfer
#print axioms Lumii.Driver.signed_transfer
#print axioms Lumii.Driver.weighted_transfer
#print axioms Lumii.Driver.unit_transfer
#print axioms Lumii.Driver.circle_incidence

#check Lumii.Lens.Elimination.solve_spec
#check Lumii.Driver.LocationSolver
#check Lumii.Driver.HyperplaneSolver
#check Lumii.Driver.location_adapter
#check Lumii.Driver.location_link
#print axioms Lumii.Lens.Elimination.solve_spec
#print axioms Lumii.Driver.equation_scan
#print axioms Lumii.Driver.location_adapter
#print axioms Lumii.Driver.location_link
#print axioms Lumii.Driver.double_test
#print axioms Lumii.Driver.double_spec
#check Lumii.Driver.optimal_plane
#print axioms Lumii.Driver.optimal_plane
#print axioms Lumii.Driver.recover_plane
#print axioms Lumii.Driver.report_plane
#check Lumii.Driver.location_transfer
#check Lumii.Driver.count_link
#print axioms Lumii.Driver.location_transfer
#print axioms Lumii.Driver.count_link
#check Lumii.Driver.output_interfaces
#check Lumii.Driver.hyperplane_transfer
#check Lumii.Driver.hyperplane_machine
#check Lumii.Driver.circle_hyperplane
#print axioms Lumii.Driver.dropLabels_run
#print axioms Lumii.Driver.count_adapter
#print axioms Lumii.Driver.output_interfaces
#print axioms Lumii.Driver.hyperplane_transfer
#print axioms Lumii.Driver.hyperplane_machine
#print axioms Lumii.Driver.circle_hyperplane

#check Lumii.ScoreBound.grid
#check Lumii.ScoreBound.two_weight_bound
#check Lumii.ScoreBound.script_lower
#check Lumii.ScoreBound.script_upper
#check Lumii.ScoreBound.factor
#print axioms Lumii.ScoreBound.affine
#print axioms Lumii.ScoreBound.count_forms
#print axioms Lumii.ScoreBound.score_forms
#check Lumii.ScoreBound.linear_score_forms
#print axioms Lumii.ScoreBound.linear_score_forms
#check Lumii.ScoreBound.eval_linear
#check Lumii.ScoreBound.run_eq_foldl_offers
#check Lumii.ScoreBound.ordered_offers
#print axioms Lumii.ScoreBound.eval_linear
#print axioms Lumii.ScoreBound.run_eq_foldl_offers
#print axioms Lumii.ScoreBound.ordered_offers
#print axioms Lumii.ScoreBound.grid
#print axioms Lumii.ScoreBound.two_weight_bound
#print axioms Lumii.ScoreBound.script_forms
#print axioms Lumii.ScoreBound.script_lower
#print axioms Lumii.ScoreBound.script_upper
#print axioms Lumii.ScoreBound.axis_step
#print axioms Lumii.ScoreBound.prize_pattern
#print axioms Lumii.ScoreBound.factor
#print axioms Lumii.ScoreBound.exists_best
#check Lumii.ScoreBound.linear_formula
#print axioms Lumii.ScoreBound.Formula.correction_spec
#print axioms Lumii.ScoreBound.Formula.cost_axis
#print axioms Lumii.ScoreBound.linear_formula
#check Lumii.ScoreBound.minimum_forms
#check Lumii.ScoreBound.every_size
#print axioms Lumii.ScoreBound.extends_grid
#print axioms Lumii.ScoreBound.at_centre
#print axioms Lumii.ScoreBound.minimum_forms
#print axioms Lumii.ScoreBound.padded_bound
#print axioms Lumii.ScoreBound.every_size
#print axioms Lumii.ScoreBound.bits_nonneg
#print axioms Lumii.ScoreBound.bits_demand
#print axioms Lumii.ScoreBound.prize_le_pattern
#print axioms Lumii.ScoreBound.demand_prize
#check Lumii.ScoreBound.layer_bound
#print axioms Lumii.ScoreBound.layer_bound
#check Lumii.ScoreBound.approximation_upper
#print axioms Lumii.ScoreBound.approximation_upper
#print axioms Lumii.ScoreBound.agreements_self
#print axioms Lumii.ScoreBound.pair_agreements
#print axioms Lumii.ScoreBound.agreement_count
#print axioms Lumii.ScoreBound.assignments_card
#print axioms Lumii.ScoreBound.agreement_moment
#check Lumii.ScoreBound.approximation_forms
#print axioms Lumii.ScoreBound.approximation_forms
#print axioms Lumii.ScoreBound.demand_cover
#check Lumii.ScoreBound.near_exact
#print axioms Lumii.ScoreBound.near_exact
#print axioms Lumii.ScoreBound.capacity
#check Lumii.ScoreBound.approximation_lower
#print axioms Lumii.ScoreBound.approximation_lower
#print axioms Lumii.ScoreBound.exponent_spec
#print axioms Lumii.ScoreBound.exponent_at
#print axioms Lumii.ScoreBound.critical_mul
#print axioms Lumii.ScoreBound.critical_bounds
#print axioms Lumii.ScoreBound.good_card
#print axioms Lumii.ScoreBound.shared_value
#print axioms Lumii.ScoreBound.charge
#print axioms Lumii.ScoreBound.perturb
#print axioms Lumii.ScoreBound.demand_loss
#print axioms Lumii.ScoreBound.separate
#print axioms Lumii.ScoreBound.universal_subset
#print axioms Lumii.ScoreBound.clip_prize
#print axioms Lumii.ScoreBound.interior_card
#print axioms Lumii.ScoreBound.axis_endpoints
#print axioms Lumii.ScoreBound.adjacent_loss
#print axioms Lumii.ScoreBound.inner_value
#print axioms Lumii.ScoreBound.interior_pairing
#print axioms Lumii.ScoreBound.pair_count
#check Lumii.ScoreBound.tradeoff
#check Lumii.ScoreBound.real_critical
#print axioms Lumii.ScoreBound.tradeoff
#print axioms Lumii.ScoreBound.adjusted_valid
#print axioms Lumii.ScoreBound.real_critical
#print axioms Lumii.ScoreBound.average_linear
#print axioms Lumii.ScoreBound.binary_critical
#print axioms Lumii.ScoreBound.pair_scores
#print Lumii.ScoreBound.MinimumAt
#check Lumii.ScoreBound.critical_minima
#check Lumii.ScoreBound.above_critical
#print axioms Lumii.ScoreBound.critical_minima
#print axioms Lumii.ScoreBound.above_critical
#print axioms Lumii.Driver.RunsOn.relocate
#print axioms Lumii.Driver.report
#print axioms Lumii.Lens.encoding
#print Lumii.Driver.DegeneracySolver
#check Lumii.Driver.decision_link
#print axioms Lumii.Driver.decision_link
#print Lumii.Driver.Faster
#print Lumii.Driver.LogSaving
#print axioms Lumii.Driver.Faster.transfer
#print axioms Lumii.Driver.Faster.scale
#print axioms Lumii.Driver.clog_square
#print axioms Lumii.Driver.LogSaving.transfer
#print axioms Lumii.Driver.LogSaving.scale
#check Lumii.Driver.conditional_exponent
#check Lumii.Driver.circle_log
#print axioms Lumii.Driver.conditional_exponent
#print axioms Lumii.Driver.count_log
#print axioms Lumii.Driver.location_log
#print axioms Lumii.Driver.LogSaving.planar
#print axioms Lumii.Driver.circle_log

#check Lumii.Driver.sphereMachine
#check Lumii.Driver.linear_signed_ball_machine
#check Lumii.Driver.all_counts
#print Lumii.Driver.Consensus.RegistrationCount
#print Lumii.Driver.Consensus.UnpairedCount
#check Lumii.Driver.Consensus.match_decision
#check Lumii.Driver.Consensus.unpaired_machine
#check Lumii.Driver.Consensus.unpaired_count_machine
#print axioms Lumii.Driver.plane
#print axioms Lumii.Driver.capPlanar
#print axioms Lumii.Driver.oriented
#print axioms Lumii.Driver.capMachine
#print axioms Lumii.Driver.sphereMachine
#print axioms Lumii.Driver.linear_signed_ball_machine
#print axioms Lumii.Driver.keep_count
#print axioms Lumii.Driver.all_counts
#print axioms Lumii.Driver.indexed
#print axioms Lumii.Driver.Consensus.magnitude_pos
#print axioms Lumii.Driver.Consensus.vote_bound
#print axioms Lumii.Driver.Consensus.spacing_rat
#print axioms Lumii.Driver.Consensus.spacing_flow
#print axioms Lumii.Driver.Consensus.det_error
#print axioms Lumii.Driver.Consensus.index_sep
#print axioms Lumii.Driver.Consensus.curve_volume
#print axioms Lumii.Driver.Consensus.curve_bound
#print axioms Lumii.Driver.Consensus.matched_votes
#print axioms Lumii.Driver.Consensus.realize_votes
#print axioms Lumii.Driver.Consensus.vote_clouds
#print axioms Lumii.Driver.Consensus.match_encoder
#print axioms Lumii.Driver.Consensus.match_count_machine
#print axioms Lumii.Driver.Consensus.mem_contacts
#print axioms Lumii.Driver.Consensus.MatchingAt.subset
#print axioms Lumii.Driver.Consensus.contacts_close
#print axioms Lumii.Driver.Consensus.contacts_matching
#print axioms Lumii.Driver.Consensus.contacts_opt
#print axioms Lumii.Driver.Consensus.MatchingOpt.unique
#print axioms Lumii.Driver.Consensus.contacts_reorder
#print axioms Lumii.Driver.Consensus.distinct_shift
#print axioms Lumii.Driver.Consensus.cloud_spacing
#print axioms Lumii.Driver.Consensus.exposed_clouds
#print axioms Lumii.Driver.Consensus.strict_clouds
#print axioms Lumii.Driver.Consensus.diagonal_card
#print axioms Lumii.Driver.Consensus.diagonal_subset
#print axioms Lumii.Driver.Consensus.isolated
#print axioms Lumii.Driver.Consensus.contact_bound
#print axioms Lumii.Driver.Consensus.unpaired_votes
#print axioms Lumii.Driver.Consensus.MatchCount.restrict
#print axioms Lumii.Driver.Consensus.encoded_count
#print axioms Lumii.Driver.Consensus.match_adapter
#print axioms Lumii.Driver.Consensus.match_decision
#print axioms Lumii.Driver.Consensus.match_exponent
#print axioms Lumii.Driver.Consensus.match_log
#print axioms Lumii.Driver.lookup
#print axioms Lumii.Driver.tabulate
#print axioms Lumii.Driver.Computes.onTable
#print axioms Lumii.Driver.Circuit.batch
#print axioms Lumii.Driver.words_batch
#print axioms Lumii.Driver.rows_batch
#print axioms Lumii.Driver.Computes.onBatches
#print axioms Lumii.Driver.twoScans
#print axioms Lumii.Driver.Consensus.bin_cover
#print axioms Lumii.Driver.Consensus.bin_unique
#print axioms Lumii.Driver.Consensus.bin_close
#print axioms Lumii.Driver.Consensus.bin_test
#print axioms Lumii.Driver.Consensus.slots_nonneg
#print axioms Lumii.Driver.Consensus.filled_slot
#print axioms Lumii.Driver.Consensus.vacant_slot
#print axioms Lumii.Driver.Consensus.local_score
#print axioms Lumii.Driver.Consensus.slot_order
#print axioms Lumii.Driver.Consensus.trial_spec
#print axioms Lumii.Driver.Consensus.match_result
#print axioms Lumii.Driver.Consensus.separated_matching
#print axioms Lumii.Driver.Consensus.slot_scan
#print axioms Lumii.Driver.Consensus.slot_lookup
#print axioms Lumii.Driver.Consensus.trial_machine
#print axioms Lumii.Driver.Consensus.match_search
#print axioms Lumii.Driver.Consensus.partner_spec
#print axioms Lumii.Driver.Consensus.partner_table
#print axioms Lumii.Driver.Consensus.unpaired_machine
#print axioms Lumii.Driver.Consensus.separated_count_machine
#print axioms Lumii.Driver.Consensus.unpaired_count_machine

#print axioms Lumii.Driver.protect_rows
#print axioms Lumii.Driver.keep_location
#print axioms Lumii.Driver.seq_assoc
#print axioms Lumii.Driver.Consensus.fallback
#print axioms Lumii.Driver.Consensus.repair
#print axioms Lumii.Driver.Consensus.fallback_hit
#print axioms Lumii.Driver.Consensus.repair_dominates
#print axioms Lumii.Driver.Consensus.repair_contacts
#print axioms Lumii.Driver.Consensus.repair_optimal
#print axioms Lumii.Driver.Consensus.repair_flow
#print Lumii.Driver.Consensus.RegistrationLocation
#print Lumii.Driver.Consensus.UnpairedLocation
#print Lumii.Driver.Consensus.PrescribedLocation
#print axioms Lumii.Driver.Consensus.PrescribedLocation
#print axioms Lumii.Driver.Consensus.UnpairedLocation
#print axioms Lumii.Driver.Consensus.RegistrationLocation
#print axioms Lumii.Driver.Consensus.prescribed_location_machine
#print axioms Lumii.Driver.Consensus.unpaired_location_machine
#print axioms Lumii.Driver.plane_decision
#print axioms Lumii.Driver.location_decision
#print axioms Lumii.Driver.location_exponent
#check Lumii.Driver.Consensus.vote_location
#check Lumii.Driver.Consensus.match_hyperplane
#print axioms Lumii.Driver.Consensus.vote_link
#print axioms Lumii.Driver.Consensus.encoded_location
#print axioms Lumii.Driver.Consensus.vote_location
#print axioms Lumii.Driver.Consensus.match_location_adapter
#print axioms Lumii.Driver.Consensus.match_hyperplane
#print axioms Lumii.Driver.Consensus.match_location_log
#print axioms Lumii.Driver.Consensus.match_location_exponent

#print axioms Lumii.Driver.external
#print axioms Lumii.PlaneCut.Reduce.Machine.local_profile
#print axioms Lumii.Lens.incidence_spec
#print axioms Lumii.WeightScript.feature_cost
#print axioms Lumii.PlaneCut.Cost.cell_bound
#print axioms Lumii.Driver.invoke
#print axioms Lumii.MachineCircles.deadline_spec
#print axioms Lumii.Lens.near_iff
#print axioms Lumii.Lens.far_iff
#print axioms Lumii.Driver.computeHeight
#print axioms Lumii.PlaneCut.Reduce.Catalogue.parameters

#print Lumii.Driver.Addressed.ArrayRuns
#print Lumii.Driver.Addressed.Port.Runs
#print Lumii.Driver.Addressed.Port.Represents
#print Lumii.Driver.Addressed.request
#print Lumii.Driver.Addressed.Port.respond
#check Lumii.Driver.Addressed.simulate
#check Lumii.Driver.Addressed.Port.single_access
#check Lumii.Driver.Addressed.unit_ball
#check Lumii.Driver.Addressed.signed_ball
#print axioms Lumii.Driver.Addressed.count_le
#print axioms Lumii.Driver.Addressed.logical_spec
#print axioms Lumii.Driver.Addressed.cell_lt
#print axioms Lumii.Driver.Addressed.cell_eq
#print axioms Lumii.Driver.Addressed.Bank.unpack_length
#print axioms Lumii.Driver.Addressed.Bank.unpack_pack
#print axioms Lumii.Driver.Addressed.Bank.read_top
#print axioms Lumii.Driver.Addressed.Bank.unpack_pop
#print axioms Lumii.Driver.Addressed.Bank.unpack_push
#print axioms Lumii.Driver.Addressed.decode_act
#print axioms Lumii.Driver.Addressed.step_safe
#print axioms Lumii.Driver.Addressed.active_lt
#print axioms Lumii.Driver.Addressed.decode_load
#print axioms Lumii.Driver.Addressed.decode_step
#print axioms Lumii.Driver.Addressed.decode_run
#print axioms Lumii.Driver.Addressed.fits_width
#print axioms Lumii.Driver.Addressed.simulate
#print axioms Lumii.Driver.Addressed.Port.Span.refl
#print axioms Lumii.Driver.Addressed.Port.Span.single
#print axioms Lumii.Driver.Addressed.Port.Span.join
#print axioms Lumii.Driver.Addressed.Port.read_prefix
#print axioms Lumii.Driver.Addressed.Port.commit
#print axioms Lumii.Driver.Addressed.Port.one_instruction
#print axioms Lumii.Driver.Addressed.Port.image_extend
#print axioms Lumii.Driver.Addressed.Port.decode_image
#print axioms Lumii.Driver.Addressed.Port.image_represents
#print axioms Lumii.Driver.Addressed.Port.load_represents
#print axioms Lumii.Driver.Addressed.Port.load_image_mem_unused
#print axioms Lumii.Driver.Addressed.Port.span_prefix
#print axioms Lumii.Driver.Addressed.Port.halt
#print axioms Lumii.Driver.Addressed.Port.single_access
#print axioms Lumii.Driver.Addressed.unit_ball
#print axioms Lumii.Driver.Addressed.signed_ball

#print Lumii.Driver.Consensus.RawMatchingAt
#check Lumii.Driver.Consensus.raw_unpaired_machine
#check Lumii.Driver.Consensus.vote_answer
#print axioms Lumii.Driver.Consensus.act_circuit
#print axioms Lumii.Driver.Consensus.raw_matching_iff
#print axioms Lumii.Driver.Consensus.raw_unpaired_machine
#print axioms Lumii.Driver.Consensus.repair_compute
#print axioms Lumii.Driver.report_location
#print axioms Lumii.Driver.Consensus.repair_answer
#print axioms Lumii.Driver.Consensus.vote_answer

#print Lumii.Driver.Addressed.Primitive.Store
#print Lumii.Driver.Addressed.Primitive.tick
#print Lumii.Driver.Addressed.Primitive.Safe
#check Lumii.Driver.Addressed.Primitive.emit_correct
#check Lumii.Driver.Addressed.Primitive.block_span
#print axioms Lumii.Driver.Addressed.Primitive.Block.Safe.fits
#print axioms Lumii.Driver.Addressed.Primitive.need_lt
#print axioms Lumii.Driver.Addressed.Primitive.emit_height
#print axioms Lumii.Driver.Addressed.Primitive.emit_correct
#print axioms Lumii.Driver.Addressed.Primitive.Span.refl
#print axioms Lumii.Driver.Addressed.Primitive.Span.single
#print axioms Lumii.Driver.Addressed.Primitive.Span.join
#print axioms Lumii.Driver.Addressed.Primitive.Atom.valid_cut
#print axioms Lumii.Driver.Addressed.Primitive.Atom.perform_cut
#print axioms Lumii.Driver.Addressed.Primitive.Test.check_cut
#print axioms Lumii.Driver.Addressed.Primitive.block_span
#print Lumii.Driver.Addressed.Primitive.Runs
#check Lumii.Driver.Addressed.Primitive.compiled
#check Lumii.Driver.Addressed.Primitive.compile_controls
#check Lumii.Driver.Addressed.Primitive.unit_ball
#check Lumii.Driver.Addressed.Primitive.signed_ball
#check Lumii.Driver.Addressed.Primitive.translation
#check Lumii.Driver.Addressed.Primitive.raw_matching
#print axioms Lumii.Driver.Addressed.Primitive.some_mem_controls
#print axioms Lumii.Driver.Addressed.Primitive.entry_mem
#print axioms Lumii.Driver.Addressed.Primitive.tick_mem
#print axioms Lumii.Driver.Addressed.Primitive.reachable_control
#print axioms Lumii.Driver.Addressed.Primitive.controls_length_le
#print axioms Lumii.Driver.Addressed.Primitive.compile_length
#print axioms Lumii.Driver.Addressed.Primitive.compile_getElem?
#print axioms Lumii.Driver.Addressed.Primitive.compile_height
#print axioms Lumii.Driver.Addressed.Primitive.cut_extend
#print axioms Lumii.Driver.Addressed.Primitive.cut_represents
#print axioms Lumii.Driver.Addressed.Primitive.load_mem_unused
#print axioms Lumii.Driver.Addressed.Primitive.one_instruction
#print axioms Lumii.Driver.Addressed.Primitive.span_prefix
#print axioms Lumii.Driver.Addressed.Primitive.compiled
#print axioms Lumii.Driver.Addressed.Primitive.emit_nodes
#print axioms Lumii.Driver.Addressed.Primitive.compile_controls
#print axioms Lumii.Driver.Addressed.Primitive.unit_ball
#print axioms Lumii.Driver.Addressed.Primitive.signed_ball
#print axioms Lumii.Driver.Addressed.Primitive.translation
#print axioms Lumii.Driver.Addressed.Primitive.raw_matching

#check Lumii.Driver.Addressed.Primitive.Flat.Step.deterministic
#check Lumii.Driver.Addressed.Primitive.Flat.Step.valid
#check Lumii.Driver.Addressed.Primitive.Flat.getElem_locate
#check Lumii.Driver.Addressed.Primitive.Flat.code_locate
#check Lumii.Driver.Addressed.Primitive.Flat.stop_val
#check Lumii.Driver.Addressed.Primitive.Flat.stop_iff
#check Lumii.Driver.Addressed.Primitive.Flat.project_exit
#check Lumii.Driver.Addressed.Primitive.Flat.project_safe
#check Lumii.Driver.Addressed.Primitive.Flat.project_step
#check Lumii.Driver.Addressed.Primitive.Flat.project_reachable
#check Lumii.Driver.Addressed.Primitive.Flat.Trace.unique
#check Lumii.Driver.Addressed.Primitive.Flat.represents_pc
#check Lumii.Driver.Addressed.Primitive.Flat.flatten_runs
#check Lumii.Driver.Addressed.Primitive.Flat.compiled
#check Lumii.Driver.Addressed.Primitive.Flat.rom_size
#check Lumii.Driver.Addressed.Primitive.Flat.unit_ball
#check Lumii.Driver.Addressed.Primitive.Flat.weighted_unit_ball
#check Lumii.Driver.Addressed.Primitive.Flat.signed_ball
#check Lumii.Driver.Addressed.Primitive.Flat.translation
#check Lumii.Driver.Addressed.Primitive.Flat.raw_matching
#check Lumii.Driver.Addressed.Primitive.Flat.grouped
#check Lumii.Driver.grouped_run
#check Lumii.Driver.grouped_machine
#check Lumii.Driver.Consensus.AxisBox.distSq_le
#check Lumii.Driver.Consensus.hits_subset_possible
#check Lumii.Driver.Consensus.BoxCert.bound
#check Lumii.Driver.Consensus.mem_root_of_hit
#check Lumii.Driver.Consensus.hits_empty_outside
#check Lumii.Driver.Consensus.BoxCert.global_bound
#check Lumii.Driver.Consensus.stable_depth
#check Lumii.Driver.Consensus.stable_edges
#check Lumii.Driver.Consensus.Clique.erase_subset_neighbors
#check Lumii.Driver.Consensus.CliqueCert.bound
#check Lumii.Driver.Consensus.CliqueCert.branch_global
#check Lumii.Driver.Consensus.CliqueCert.maximum
#check Lumii.Driver.Consensus.hits_clique
#check Lumii.Driver.Consensus.CliqueCert.hits_bound
#check Lumii.Driver.Consensus.stable_overlap
#check Lumii.Driver.Consensus.stable_maximum_clique
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Step.deterministic
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Step.valid
#print axioms Lumii.Driver.Addressed.Primitive.Flat.getElem_locate
#print axioms Lumii.Driver.Addressed.Primitive.Flat.code_locate
#print axioms Lumii.Driver.Addressed.Primitive.Flat.stop_val
#print axioms Lumii.Driver.Addressed.Primitive.Flat.stop_iff
#print axioms Lumii.Driver.Addressed.Primitive.Flat.project_exit
#print axioms Lumii.Driver.Addressed.Primitive.Flat.project_safe
#print axioms Lumii.Driver.Addressed.Primitive.Flat.project_step
#print axioms Lumii.Driver.Addressed.Primitive.Flat.project_reachable
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Trace.unique
#print axioms Lumii.Driver.Addressed.Primitive.Flat.represents_pc
#print axioms Lumii.Driver.Addressed.Primitive.Flat.flatten_runs
#print axioms Lumii.Driver.Addressed.Primitive.Flat.compiled
#print axioms Lumii.Driver.Addressed.Primitive.Flat.rom_size
#print axioms Lumii.Driver.Addressed.Primitive.Flat.unit_ball
#print axioms Lumii.Driver.Addressed.Primitive.Flat.weighted_unit_ball
#print axioms Lumii.Driver.Addressed.Primitive.Flat.signed_ball
#print axioms Lumii.Driver.Addressed.Primitive.Flat.translation
#print axioms Lumii.Driver.Addressed.Primitive.Flat.raw_matching
#print axioms Lumii.Driver.Addressed.Primitive.Flat.grouped
#print axioms Lumii.Driver.grouped_run
#print axioms Lumii.Driver.grouped_machine
#print axioms Lumii.Driver.Consensus.AxisBox.distSq_le
#print axioms Lumii.Driver.Consensus.hits_subset_possible
#print axioms Lumii.Driver.Consensus.BoxCert.bound
#print axioms Lumii.Driver.Consensus.mem_root_of_hit
#print axioms Lumii.Driver.Consensus.hits_empty_outside
#print axioms Lumii.Driver.Consensus.BoxCert.global_bound
#print axioms Lumii.Driver.Consensus.stable_depth
#print axioms Lumii.Driver.Consensus.stable_edges
#print axioms Lumii.Driver.Consensus.Clique.erase_subset_neighbors
#print axioms Lumii.Driver.Consensus.CliqueCert.bound
#print axioms Lumii.Driver.Consensus.CliqueCert.branch_global
#print axioms Lumii.Driver.Consensus.CliqueCert.maximum
#print axioms Lumii.Driver.Consensus.hits_clique
#print axioms Lumii.Driver.Consensus.CliqueCert.hits_bound
#print axioms Lumii.Driver.Consensus.stable_overlap
#print axioms Lumii.Driver.Consensus.stable_maximum_clique

#check Lumii.Driver.Consensus.stable_hits
#check Lumii.Driver.Consensus.stable_fixed_hits
#check Lumii.Driver.Consensus.dist_meanVote_le
#check Lumii.Driver.Consensus.stable_mean_hits
#check Lumii.Driver.Consensus.AxisBox.clamp_mem
#check Lumii.Driver.Consensus.AxisBox.dist_clamp_le
#check Lumii.Driver.Consensus.hits_subset_clamp
#check Lumii.Driver.Consensus.BoxCert.global_bound_of_votes_mem
#print axioms Lumii.Driver.Consensus.stable_hits
#print axioms Lumii.Driver.Consensus.stable_fixed_hits
#print axioms Lumii.Driver.Consensus.dist_meanVote_le
#print axioms Lumii.Driver.Consensus.stable_mean_hits
#print axioms Lumii.Driver.Consensus.AxisBox.clamp_mem
#print axioms Lumii.Driver.Consensus.AxisBox.dist_clamp_le
#print axioms Lumii.Driver.Consensus.hits_subset_clamp
#print axioms Lumii.Driver.Consensus.BoxCert.global_bound_of_votes_mem

#check Lumii.Driver.Consensus.refitScore_le_iff
#check Lumii.Driver.Consensus.refitScore_eq_iff
#check Lumii.Driver.Consensus.refitScore_mono
#check Lumii.Driver.Consensus.RefitCert.bound
#check Lumii.Driver.Consensus.RefitCert.global_bound_of_votes_mem
#check Lumii.Driver.Consensus.stable_refit
#check Lumii.Driver.Consensus.stable_refit_hits
#print axioms Lumii.Driver.Consensus.refitScore_le_iff
#print axioms Lumii.Driver.Consensus.refitScore_eq_iff
#print axioms Lumii.Driver.Consensus.refitScore_mono
#print axioms Lumii.Driver.Consensus.RefitCert.bound
#print axioms Lumii.Driver.Consensus.RefitCert.global_bound_of_votes_mem
#print axioms Lumii.Driver.Consensus.stable_refit
#print axioms Lumii.Driver.Consensus.stable_refit_hits

#check Lumii.Driver.Consensus.kCliques
#check Lumii.Driver.Consensus.mem_kCliques
#check Lumii.Driver.Consensus.kCliques_zero
#check Lumii.Driver.Consensus.CliqueCert.kCliques_empty
#check Lumii.Driver.Consensus.kCliques_peel
#check Lumii.Driver.Consensus.kCliques_branch
#check Lumii.Driver.Consensus.kCliques_branch_disjoint
#check Lumii.Driver.Consensus.card_kCliques_branch
#check Lumii.Driver.Consensus.stable_clique_means
#check Lumii.Driver.Consensus.stable_clique_mean_counts
#print axioms Lumii.Driver.Consensus.kCliques
#print axioms Lumii.Driver.Consensus.mem_kCliques
#print axioms Lumii.Driver.Consensus.kCliques_zero
#print axioms Lumii.Driver.Consensus.CliqueCert.kCliques_empty
#print axioms Lumii.Driver.Consensus.kCliques_peel
#print axioms Lumii.Driver.Consensus.kCliques_branch
#print axioms Lumii.Driver.Consensus.kCliques_branch_disjoint
#print axioms Lumii.Driver.Consensus.card_kCliques_branch
#print axioms Lumii.Driver.Consensus.stable_clique_means
#print axioms Lumii.Driver.Consensus.stable_clique_mean_counts

#check Lumii.Driver.Consensus.polar_factor
#print axioms Lumii.Driver.Consensus.polar_factor

#check Lumii.Driver.Consensus.matrixRows
#check Lumii.Driver.Consensus.act_matrixRows
#check Lumii.Driver.Consensus.act_isometry
#check Lumii.Driver.Consensus.polar_error
#print axioms Lumii.Driver.Consensus.matrixRows
#print axioms Lumii.Driver.Consensus.act_matrixRows
#print axioms Lumii.Driver.Consensus.act_isometry
#print axioms Lumii.Driver.Consensus.polar_error

#check Lumii.Driver.Consensus.polar_votes
#check Lumii.Driver.Consensus.stable_registration
#print axioms Lumii.Driver.Consensus.polar_votes
#print axioms Lumii.Driver.Consensus.stable_registration

#check Lumii.Driver.Addressed.Primitive.Flat.ordered_unit_ball
#check Lumii.Driver.Addressed.Primitive.Flat.ordered_signed_ball
#print axioms Lumii.Driver.Addressed.Primitive.Flat.ordered_unit_ball
#print axioms Lumii.Driver.Addressed.Primitive.Flat.ordered_signed_ball

/-! ### Facet traversal -/

#print axioms Lumii.Facet.neg_span_lt_enter
#print axioms Lumii.Facet.enter_lt_leave
#print axioms Lumii.Facet.leave_lt_span
#print axioms Lumii.Facet.ray_peripheral_closed
#print axioms Lumii.Facet.ray_peripheral_open
#print axioms Lumii.Facet.walk_peripheral_iff
#print axioms Lumii.Facet.walk_central_iff
#print axioms Lumii.Facet.ray_north_iff
#print axioms Lumii.Facet.ray_south_iff
#print axioms Lumii.Facet.leave_two_lt_neg_one
#print axioms Lumii.Facet.neg_one_lt_enter_one
#print axioms Lumii.Facet.leave_one_lt_enter_zero
#print axioms Lumii.Facet.leave_zero_lt_enter_four
#print axioms Lumii.Facet.leave_four_lt_one
#print axioms Lumii.Facet.one_lt_enter_three
#print axioms Lumii.Facet.arc_order
#print axioms Lumii.Facet.walk_north_iff
#print axioms Lumii.Facet.walk_south_iff

#print axioms Lumii.Facet.exists_short
#print axioms Lumii.Facet.Short.bend_sign
#print axioms Lumii.Facet.concave_iff
#print axioms Lumii.Facet.convex_iff
#print axioms Lumii.Facet.exists_convex
#print axioms Lumii.Facet.supports_eq
#print axioms Lumii.Facet.support_reindex
#print axioms Lumii.Facet.support_dist_gt_two
#print axioms Lumii.Facet.supportCentre_injective
#print axioms Lumii.Facet.support_bot
#print axioms Lumii.Facet.support_five_components
#print axioms Lumii.Facet.support_three_f_edges

#print axioms Lumii.Facet.chord_centre_left
#print axioms Lumii.Facet.RightInward.short_chord
#print axioms Lumii.Facet.walk_central_right
#print axioms Lumii.Facet.walk_off_left
#print axioms Lumii.Facet.base_central_right
#print axioms Lumii.Facet.base_off_left
#print axioms Lumii.Facet.baseRange_near
#print axioms Lumii.Facet.base_added_left

#print axioms Lumii.Facet.strictMono_stop
#print axioms Lumii.Facet.vertex_stop
#print axioms Lumii.Facet.interior_free
#print axioms Lumii.Facet.arc_support
#print axioms Lumii.Facet.arc_unique
#print axioms Lumii.Facet.arcs_cover
#print axioms Lumii.Facet.concave_order

#print axioms Lumii.Facet.anchor_mem
#print axioms Lumii.Facet.old_face
#print axioms Lumii.Facet.new_face
#print axioms Lumii.Facet.old_face_walk
#print axioms Lumii.Facet.old_walk_mem
#print axioms Lumii.Facet.old_anchors
#print axioms Lumii.Facet.no_earlier_anchor
#print axioms Lumii.Facet.old_right
#print axioms Lumii.Facet.old_bounded

#check Lumii.Facet.total_visited_bound
#print axioms Lumii.Facet.at_most_sixteen
#print axioms Lumii.Facet.unbracketed_bound_of_packing
#print axioms Lumii.Facet.loose_bound_of_packing
#print axioms Lumii.Facet.visited_bound
#print axioms Lumii.Facet.total_visited_bound
#print axioms Lumii.Facet.loose_bound
#print axioms Lumii.Facet.loose_bound_common

#print axioms Lumii.Facet.old_arc_image
#print axioms Lumii.Facet.old_arc_subset
#print axioms Lumii.Facet.old_arc_preconnected
#print axioms Lumii.Facet.anchor_mem_old_arc
#print axioms Lumii.Facet.anchors_same_old_edge

#print axioms Lumii.Facet.regular_pair
#print axioms Lumii.Facet.poles_free
#print axioms Lumii.Facet.no_triple

#check Lumii.Facet.first_traversal
#check Lumii.Facet.five_on_first_traversal
#print axioms Lumii.Facet.walk_meets_base
#print axioms Lumii.Facet.erase_base
#print axioms Lumii.Facet.first_traversal
#print axioms Lumii.Facet.five_on_first_traversal

#print axioms Lumii.Facet.anchor_vertex
#print axioms Lumii.Facet.anchor_old
#print axioms Lumii.Facet.anchors_distinct
#print axioms Lumii.Facet.walk_added_iff
#print axioms Lumii.Facet.walk_endpoint_iff
#print axioms Lumii.Facet.walk_endpoint
#print axioms Lumii.Facet.walk_vertex_iff
#print axioms Lumii.Facet.baseWalk_vertex_iff

/-! ### Static trace masks -/

#check Lumii.PlaneCut.Trace.Static.cell_spec
#print axioms Lumii.PlaneCut.Trace.Static.rep_radial
#print axioms Lumii.PlaneCut.Trace.Static.rep_side
#print axioms Lumii.PlaneCut.Trace.Static.rep_ends
#print axioms Lumii.PlaneCut.Trace.Static.rep_raw
#print axioms Lumii.PlaneCut.Trace.Static.rep_tests
#print axioms Lumii.PlaneCut.Trace.Static.cell_spec

#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.lt
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.le
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.eq

#print axioms Lumii.PlaneCut.Trace.Static.pack_copy
#print axioms Lumii.PlaneCut.Trace.Static.pack_slot
#print axioms Lumii.PlaneCut.Trace.Static.pack_param
#print axioms Lumii.PlaneCut.Trace.Static.pack_neg
#print axioms Lumii.PlaneCut.Trace.Static.pack_both
#print axioms Lumii.PlaneCut.Trace.Static.pack_either
#print axioms Lumii.PlaneCut.Trace.Static.pack_cut
#print axioms Lumii.PlaneCut.Trace.Static.Represents.copy
#print axioms Lumii.PlaneCut.Trace.Static.Represents.both
#print axioms Lumii.PlaneCut.Trace.Static.Represents.neg
#print axioms Lumii.PlaneCut.Trace.Static.Represents.either
#print axioms Lumii.PlaneCut.Trace.Static.Represents.pivot
#print axioms Lumii.PlaneCut.Trace.Static.rep_slot
#print axioms Lumii.PlaneCut.Trace.Static.rep_param

#print axioms Lumii.PlaneCut.Trace.Static.rep_height
#print axioms Lumii.PlaneCut.Trace.Static.rep_lower
#print axioms Lumii.PlaneCut.Trace.Static.rep_upper
#print axioms Lumii.PlaneCut.Trace.Static.rep_inRegion
#print axioms Lumii.PlaneCut.Trace.Static.rep_inClosed

#print axioms Lumii.PlaneCut.Trace.Static.coeff_append
#print axioms Lumii.PlaneCut.Trace.Static.coeff_weave
#print axioms Lumii.PlaneCut.Trace.Static.coeff_delta
#print axioms Lumii.PlaneCut.Trace.Static.signs_correct
#print axioms Lumii.PlaneCut.Trace.Static.base_pos

#check Lumii.PlaneCut.Trace.Static.pair_spec
#print axioms Lumii.PlaneCut.Trace.Static.pair_spec

#print axioms Lumii.PlaneCut.Trace.Static.Point.rep_centre
#print axioms Lumii.PlaneCut.Trace.Static.Point.rep_param
#print axioms Lumii.PlaneCut.Trace.Static.Point.rep_xy
#print axioms Lumii.PlaneCut.Trace.Static.Point.Rep.add
#print axioms Lumii.PlaneCut.Trace.Static.Point.Rep.sub
#print axioms Lumii.PlaneCut.Trace.Static.Point.Rep.scale
#print axioms Lumii.PlaneCut.Trace.Static.Point.Rep.turn
#print axioms Lumii.PlaneCut.Trace.Static.Point.Rep.normSq
#print axioms Lumii.PlaneCut.Trace.Static.Point.Rep.eq
#print axioms Lumii.PlaneCut.Trace.Static.Pool.rep_one
#print axioms Lumii.PlaneCut.Trace.Static.Pool.rep_insert
#print axioms Lumii.PlaneCut.Trace.Static.Pool.rep_pair
#print axioms Lumii.PlaneCut.Trace.Static.Pool.Rep.union
#print axioms Lumii.PlaneCut.Trace.Static.Pool.Rep.guard
#print axioms Lumii.PlaneCut.Trace.Static.Pool.Rep.filter

#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.inv
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.div

#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.sqrt

#print axioms Lumii.PlaneCut.Trace.Static.Layer.Rep.copy
#print axioms Lumii.PlaneCut.Trace.Static.Layer.Rep.sub
#print axioms Lumii.PlaneCut.Trace.Static.Layer.Rep.lt
#print axioms Lumii.PlaneCut.Trace.Static.Term.rep_slot
#print axioms Lumii.PlaneCut.Trace.Static.Term.rep_param
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.copy
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.add
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.sub
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.mul
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.sq
#print axioms Lumii.PlaneCut.Trace.Static.Term.Rep.neg

/-! ### RAM mask generator -/

#check Lumii.PlaneCut.Ram.Generator.halveCode_spec
#print axioms Lumii.PlaneCut.Ram.Generator.initCode_spec
#print axioms Lumii.PlaneCut.Ram.Generator.halveCode_spec

#print axioms Lumii.PlaneCut.Ram.Generator.Emits.each

#print axioms Lumii.PlaneCut.Ram.Generator.fill_run
#print axioms Lumii.PlaneCut.Ram.Generator.single_run
#print axioms Lumii.PlaneCut.Ram.Generator.Emits.singleton

#print axioms Lumii.PlaneCut.Ram.Generator.Lists.const
#print axioms Lumii.PlaneCut.Ram.Generator.Lists.append
#print axioms Lumii.PlaneCut.Ram.Generator.Lists.map

#print axioms Lumii.PlaneCut.Ram.Generator.Env.length
#print axioms Lumii.PlaneCut.Ram.Generator.push_words
#print axioms Lumii.PlaneCut.Ram.Generator.Map.id
#print axioms Lumii.PlaneCut.Ram.Generator.Map.comp
#print axioms Lumii.PlaneCut.Ram.Generator.forget
#print axioms Lumii.PlaneCut.Ram.Generator.frame_length
#print axioms Lumii.PlaneCut.Ram.Generator.Feasible.congr
#print axioms Lumii.PlaneCut.Ram.Generator.Emits.append
#print axioms Lumii.PlaneCut.Ram.Generator.Feasible.append

#print axioms Lumii.PlaneCut.Ram.Generator.enter_run
#print axioms Lumii.PlaneCut.Ram.Generator.leave_run

#check Lumii.PlaneCut.Ram.Generator.rawCode_spec
#print axioms Lumii.PlaneCut.Ram.Generator.rawCode_spec

#print axioms Lumii.PlaneCut.Ram.Generator.fields_stable
#print axioms Lumii.PlaneCut.Ram.Generator.readable_stable
#print axioms Lumii.PlaneCut.Ram.Generator.list_square
#print axioms Lumii.PlaneCut.Ram.Generator.list_bit
#print axioms Lumii.PlaneCut.Ram.Generator.list_gates

#print axioms Lumii.PlaneCut.Ram.Generator.emitRecord_run

#print axioms Lumii.PlaneCut.Ram.Generator.read_key
#print axioms Lumii.PlaneCut.Ram.Generator.read_pair
#print axioms Lumii.PlaneCut.Ram.Generator.Slot.key
#print axioms Lumii.PlaneCut.Ram.Generator.Slot.pair
#print axioms Lumii.PlaneCut.Ram.Generator.Slot.fst
#print axioms Lumii.PlaneCut.Ram.Generator.Slot.snd
#print axioms Lumii.PlaneCut.Ram.Generator.Slot.reindex
#print axioms Lumii.PlaneCut.Ram.Generator.newest
#print axioms Lumii.PlaneCut.Ram.Generator.Bit.const
#print axioms Lumii.PlaneCut.Ram.Generator.Bit.neg
#print axioms Lumii.PlaneCut.Ram.Generator.Bit.combine
#print axioms Lumii.PlaneCut.Ram.Generator.Scalar.sign
#print axioms Lumii.PlaneCut.Ram.Generator.atom
#print axioms Lumii.PlaneCut.Ram.Generator.Readable.reindex

#print axioms Lumii.PlaneCut.Ram.Generator.Reads.id
#print axioms Lumii.PlaneCut.Ram.Generator.Reads.comp
#print axioms Lumii.PlaneCut.Ram.Generator.Emits.congr
#print axioms Lumii.PlaneCut.Ram.Generator.Streams.const
#print axioms Lumii.PlaneCut.Ram.Generator.Streams.append
#print axioms Lumii.PlaneCut.Ram.Generator.Streams.map
#print axioms Lumii.PlaneCut.Ram.Generator.Streams.product
#print axioms Lumii.PlaneCut.Ram.Generator.Streams.keys

#print axioms Lumii.PlaneCut.Ram.Generator.material_floor

#print axioms Lumii.PlaneCut.Ram.Generator.Pins.front_val
#print axioms Lumii.PlaneCut.Ram.Generator.Pins.middle_val
#print axioms Lumii.PlaneCut.Ram.Generator.Pins.back_val
#print axioms Lumii.PlaneCut.Ram.Generator.Pins.middle_map
#print axioms Lumii.PlaneCut.Ram.Generator.Pins.plug
#print axioms Lumii.PlaneCut.Ram.Generator.Pins.inputs
#print axioms Lumii.PlaneCut.Ram.Generator.applyPair_eval

/-! ### RAM plotter unrolling -/

#check Lumii.PlaneCut.Ram.Unroll.link_spec
#print axioms Lumii.PlaneCut.Ram.Unroll.parameters_spec
#print axioms Lumii.PlaneCut.Ram.Unroll.plotter_spec
#print axioms Lumii.PlaneCut.Ram.Unroll.assemble_spec
#print axioms Lumii.PlaneCut.Ram.Unroll.link_spec

#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.rep_plain
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.rep_single
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.union
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.image
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.filter
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.biUnion
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.product
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.ex
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.all

#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_ret
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_pure
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_test
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_bind
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_bindM
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_map
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_traverse
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_keep
#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_emit

#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.children

#check Lumii.PlaneCut.Ram.Unroll.compile_runs
#print axioms Lumii.PlaneCut.Ram.Unroll.compile_runs
#print axioms Lumii.PlaneCut.Ram.Unroll.compile_plots

#print axioms Lumii.PlaneCut.Ram.Unroll.rep_contacts
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.inside
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.meets
#print axioms Lumii.PlaneCut.Ram.Unroll.rep_sidePoints

#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.arcs
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.cuts

#print axioms Lumii.PlaneCut.Ram.Unroll.segment_runs
#print axioms Lumii.PlaneCut.Ram.Unroll.dispatchCode_runs

#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.walls
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.ends
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.breaks
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.nodes
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.arcDomain

#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.good
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.atHeight
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.inner
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.lone
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.levels
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.blocked

#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.tokens
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.marks
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.columns

#print axioms Lumii.PlaneCut.Ram.Unroll.tune_spec

#check Lumii.PlaneCut.Ram.Unroll.plot_correct
#print axioms Lumii.PlaneCut.Ram.Unroll.plot_correct

#print axioms Lumii.PlaneCut.Ram.Unroll.val_potential

#print axioms Lumii.PlaneCut.Ram.Unroll.sites_correct
#print axioms Lumii.PlaneCut.Ram.Unroll.readFrame_correct
#print axioms Lumii.PlaneCut.Ram.Unroll.header_correct

#print axioms Lumii.PlaneCut.Ram.Unroll.Site.coords
#print axioms Lumii.PlaneCut.Ram.Unroll.Coords.pair
#print axioms Lumii.PlaneCut.Ram.Unroll.basic_correct
#print axioms Lumii.PlaneCut.Ram.Unroll.gates_correct

#print axioms Lumii.PlaneCut.Ram.Unroll.rows_correct
#print axioms Lumii.PlaneCut.Ram.Unroll.finish_correct
#print axioms Lumii.PlaneCut.Ram.Unroll.finish_engine

#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_greedy
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.select_greedy
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.select

#print axioms Lumii.PlaneCut.Ram.Unroll.Branch.eval_dedup
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.ordered
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.keys
#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.records

#print axioms Lumii.PlaneCut.Ram.Unroll.Batch.Rep.strips
#print axioms Lumii.PlaneCut.Ram.Unroll.Frame.Rep.faces
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_lexPair
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_rankReal
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_rankBound

#print axioms Lumii.PlaneCut.Ram.Unroll.val_literal
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_eqE
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_notE
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_impliesE
#print axioms Lumii.PlaneCut.Ram.Unroll.yes_allE
#print axioms Lumii.PlaneCut.Ram.Unroll.val_chooseE
#print axioms Lumii.PlaneCut.Ram.Unroll.Site.yes_eqE
#print axioms Lumii.PlaneCut.Ram.Unroll.Site.yes_leE
#print axioms Lumii.PlaneCut.Ram.Unroll.Bound.yes_eqE
#print axioms Lumii.PlaneCut.Ram.Unroll.Bound.yes_leE
#print axioms Lumii.PlaneCut.Ram.Unroll.Bound.val_rad
#print axioms Lumii.PlaneCut.Ram.Unroll.Bound.val_height

/-! ### Generating stack commands and the refit obstruction -/

#print axioms Lumii.Driver.Build.every

#print axioms Lumii.Driver.Build.Guard.Rep.not
#print axioms Lumii.Driver.Build.Guard.Rep.and
#print axioms Lumii.Driver.Build.Guard.Rep.or
#print axioms Lumii.Driver.Build.Guard.Rep.cond
#print axioms Lumii.Driver.Build.Net.Rep.zero
#print axioms Lumii.Driver.Build.Net.Rep.one
#print axioms Lumii.Driver.Build.Net.Rep.add
#print axioms Lumii.Driver.Build.Net.Rep.sub
#print axioms Lumii.Driver.Build.Net.Rep.neg
#print axioms Lumii.Driver.Build.Net.Rep.mul
#print axioms Lumii.Driver.Build.Net.Rep.div
#print axioms Lumii.Driver.Build.Net.Rep.inv
#print axioms Lumii.Driver.Build.Net.Rep.sq
#print axioms Lumii.Driver.Build.Net.Rep.sqrt
#print axioms Lumii.Driver.Build.Net.Rep.sum
#print axioms Lumii.Driver.Build.Net.Rep.le
#print axioms Lumii.Driver.Build.Net.Rep.lt
#print axioms Lumii.Driver.Build.Net.Rep.eq
#print axioms Lumii.Driver.Build.Net.Rep.max
#print axioms Lumii.Driver.Build.Net.Rep.abs
#print axioms Lumii.Driver.Build.Net.Rep.isTrue
#print axioms Lumii.Driver.Build.Net.Rep.bool
#print axioms Lumii.Driver.Build.Guard.Rep.decide

#print axioms Lumii.Driver.Build.Net.Rep.two
#print axioms Lumii.Driver.Build.Net.Rep.isFalse
#print axioms Lumii.Driver.Build.Net.Rep.atSphere
#print axioms Lumii.Driver.Build.Net.Rep.ballNormal
#print axioms Lumii.Driver.Build.Net.Rep.ballThreshold
#print axioms Lumii.Driver.Build.Net.Rep.ballHit

#print axioms Lumii.Driver.Build.Guard.Rep.branch

#print axioms Lumii.Driver.Build.Net.Rep.north
#print axioms Lumii.Driver.Build.Net.Rep.plane
#print axioms Lumii.Driver.Build.Net.Rep.lift
#print axioms Lumii.Driver.Build.Net.Rep.circleCenter
#print axioms Lumii.Driver.Build.Net.Rep.radiusSq
#print axioms Lumii.Driver.Build.Net.Rep.regular
#print axioms Lumii.Driver.Build.Net.Rep.singleton
#print axioms Lumii.Driver.Build.Net.Rep.row

#print axioms Lumii.Driver.Build.cycle

#print axioms Lumii.Driver.Build.Executes.seq
#print axioms Lumii.Driver.Build.Executes.weaken
#print axioms Lumii.Driver.Build.Executes.pull
#print axioms Lumii.Driver.Build.Executes.congr
#print axioms Lumii.Driver.Build.Executes.spare
#print axioms Lumii.Driver.Build.Executes.machine
#print axioms Lumii.Driver.Build.Executes.flow
#print axioms Lumii.Driver.Build.Does.weaken
#print axioms Lumii.Driver.Build.Does.pull
#print axioms Lumii.Driver.Build.Does.congr
#print axioms Lumii.Driver.Build.Does.seq
#print axioms Lumii.Driver.Build.Does.computes

#print axioms Lumii.Driver.Build.Cmd.Rep.does
#print axioms Lumii.Driver.Build.Cmd.Rep.executes
#print axioms Lumii.Driver.Build.Cmd.Rep.pull
#print axioms Lumii.Driver.Build.Cmd.Rep.weaken
#print axioms Lumii.Driver.Build.Cmd.Rep.congr
#print axioms Lumii.Driver.Build.Cmd.Rep.seq
#print axioms Lumii.Driver.Build.Net.Rep.header
#print axioms Lumii.Driver.Build.Net.Rep.compute
#print axioms Lumii.Driver.Build.Cmd.Rep.keep
#print axioms Lumii.Driver.Build.Cmd.Rep.bind
#print axioms Lumii.Driver.Build.Cmd.Rep.after
#print axioms Lumii.Driver.Build.Cmd.Rep.before
#print axioms Lumii.Driver.Build.Cmd.Rep.pair

#print axioms Lumii.Driver.Build.convert
#print axioms Lumii.Driver.Build.prepare
#print axioms Lumii.Driver.Build.external

#print axioms Lumii.Driver.Build.iterate
#print axioms Lumii.Driver.Build.Net.Rep.best
#print axioms Lumii.Driver.Build.offers
#print axioms Lumii.Driver.Build.filtered_offers

#print axioms Lumii.Driver.Build.labels
#print axioms Lumii.Driver.Build.report

#print axioms Lumii.Driver.Build.Net.Rep.circuit
#print axioms Lumii.Driver.Build.Net.Rep.refl
#print axioms Lumii.Driver.Build.Net.Rep.unit
#print axioms Lumii.Driver.Build.Net.Rep.trans
#print axioms Lumii.Driver.Build.Net.Rep.pull
#print axioms Lumii.Driver.Build.Net.Rep.congr
#print axioms Lumii.Driver.Build.Net.Rep.pair
#print axioms Lumii.Driver.Build.Net.Rep.fst
#print axioms Lumii.Driver.Build.Net.Rep.snd
#print axioms Lumii.Driver.Build.Net.Rep.scalar
#print axioms Lumii.Driver.Build.Net.Rep.vec
#print axioms Lumii.Driver.Build.Net.Rep.coord
#print axioms Lumii.Driver.Build.Guard.Rep.test
#print axioms Lumii.Driver.Build.Guard.Rep.congr
#print axioms Lumii.Driver.Build.Guard.Rep.pull

#print axioms Lumii.Driver.Build.total
#print axioms Lumii.Driver.Build.upper
#print axioms Lumii.Driver.Build.probe

#print axioms Lumii.Driver.Build.Net.Rep.ports_rule
#print axioms Lumii.Driver.Build.Net.Rep.ports_run

#print axioms Lumii.Driver.Build.Net.Rep.rim
#print axioms Lumii.Driver.Build.Net.Rep.down
#print axioms Lumii.Driver.Build.Net.Rep.shiftBound
#print axioms Lumii.Driver.Build.Net.Rep.eligible

#print axioms Lumii.Driver.Build.probeCaps
#print axioms Lumii.Driver.Build.probeBalls

#print axioms Lumii.Driver.Build.forward
#print axioms Lumii.Driver.Build.rewind

#print axioms Lumii.Driver.Build.stream
#print axioms Lumii.Driver.Build.remap

#print axioms Lumii.Driver.Build.accumulate
#print axioms Lumii.Driver.Build.backup
#print axioms Lumii.Driver.Build.recover
#print axioms Lumii.Driver.Build.onTape
#print axioms Lumii.Driver.Build.restore

#print axioms Lumii.Driver.Build.Net.Rep.vadd
#print axioms Lumii.Driver.Build.Net.Rep.vsub
#print axioms Lumii.Driver.Build.Net.Rep.vneg
#print axioms Lumii.Driver.Build.Net.Rep.smul
#print axioms Lumii.Driver.Build.Net.Rep.inner
#print axioms Lumii.Driver.Build.Net.Rep.norm
#print axioms Lumii.Driver.Build.Net.Rep.dist
#print axioms Lumii.Driver.Build.Net.Rep.vzero
#print axioms Lumii.Driver.Build.Net.Rep.axis
#print axioms Lumii.Driver.Build.Net.Rep.tip
#print axioms Lumii.Driver.Build.Net.Rep.nonzero
#print axioms Lumii.Driver.Build.Net.Rep.reflect
#print axioms Lumii.Driver.Build.Net.Rep.reflectSymm

#print axioms Lumii.Driver.cycle_loop

#print axioms Lumii.Driver.emitCode_spec

#print axioms Lumii.Driver.forward_loop

#print axioms Lumii.Driver.invoke_spec

#print axioms Lumii.Driver.filter_scan

#print axioms Lumii.Driver.Consensus.RefitExample.near_iff
#print axioms Lumii.Driver.Consensus.RefitExample.hub_hits
#print axioms Lumii.Driver.Consensus.RefitExample.no_face

#print axioms Lumii.Driver.Consensus.maxClique_exists
#print axioms Lumii.Driver.Consensus.refit_exists
#print axioms Lumii.Driver.Consensus.deepest_exists
#print axioms Lumii.Driver.Consensus.loses_iff
#print axioms Lumii.Driver.Consensus.two_hits
#print axioms Lumii.Driver.Consensus.IsRefit.pair
#print axioms Lumii.Driver.Consensus.refit_loss
#print axioms Lumii.Driver.Consensus.refit_loss_unique
#print axioms Lumii.Driver.Consensus.refit_loss_all

#print axioms Lumii.Driver.rewind_loop

#print axioms Lumii.PlaneCut.Ram.Radius.generate_eq

#print axioms Lumii.PlaneCut.Ram.Dfs.generate_eq

#print axioms Lumii.PlaneCut.Ram.Fast.generate_eq

/-! ### The planar base, dimensional recursion and sharp refit minima -/

#check Lumii.Driver.Build.capMachine
#print axioms Lumii.Driver.Build.capPlanar
#print axioms Lumii.Driver.Build.oriented
#print axioms Lumii.Driver.Build.capMachine

#check Lumii.Driver.Build.placementMachine
#print axioms Lumii.Driver.Build.sphereMachine
#print axioms Lumii.Driver.Build.placementMachine

#print axioms Lumii.Driver.Build.Guard.Rep.weight
#print axioms Lumii.Driver.Build.planar

#print axioms Lumii.Driver.Build.plane

#print axioms Lumii.Driver.Build.firstCoord
#print axioms Lumii.Driver.Build.secondCoord
#print axioms Lumii.Driver.Build.coordinates
#print axioms Lumii.Driver.Build.pole

#check Lumii.Driver.Consensus.RefitExample.five_votes
#check Lumii.Driver.Consensus.RefitExample.six_votes
#print axioms Lumii.Driver.Consensus.RefitExample.cards
#print axioms Lumii.Driver.Consensus.RefitExample.clique_C
#print axioms Lumii.Driver.Consensus.RefitExample.clique_T
#print axioms Lumii.Driver.Consensus.RefitExample.clique_subset
#print axioms Lumii.Driver.Consensus.RefitExample.maxClique_iff
#print axioms Lumii.Driver.Consensus.RefitExample.core_bound
#print axioms Lumii.Driver.Consensus.RefitExample.hits_eq_T
#print axioms Lumii.Driver.Consensus.RefitExample.hub_optimal
#print axioms Lumii.Driver.Consensus.RefitExample.refit_C
#print axioms Lumii.Driver.Consensus.RefitExample.refit_T
#print axioms Lumii.Driver.Consensus.RefitExample.five_votes
#print axioms Lumii.Driver.Consensus.RefitExample.six_votes

#check Lumii.Driver.Consensus.refit_minima
#print axioms Lumii.Driver.Consensus.refit_minima

/-! ### Program size, generated instructions and ordered answers -/

#check Lumii.PlaneCut.Ram.Unroll.production_plotter_size_gt
#print axioms Lumii.PlaneCut.Ram.Unroll.tune_ratio_ge
#print axioms Lumii.PlaneCut.Ram.Unroll.tune_root_capacity_gt
#print axioms Lumii.PlaneCut.Ram.Unroll.stopped_ratio_ge
#print axioms Lumii.PlaneCut.Ram.Unroll.stopped_root_capacity_gt
#print axioms Lumii.PlaneCut.Ram.Unroll.dispatch_size
#print axioms Lumii.PlaneCut.Ram.Unroll.plotter_size_gt
#print axioms Lumii.PlaneCut.Ram.Unroll.production_plotter_size_gt

#check Lumii.Driver.Build.generate_spec
#print axioms Lumii.Driver.Build.generate_spec

#check Lumii.Driver.Build.signed_run
#check Lumii.Driver.Build.weighted_run
#check Lumii.Driver.Build.unit_run
#print axioms Lumii.Driver.Build.signed_run
#print axioms Lumii.Driver.Build.weighted_run
#print axioms Lumii.Driver.Build.unit_run

#print axioms Lumii.Driver.Build.compiled_le

#check Lumii.Driver.Build.rom_runs
#check Lumii.Driver.Build.unit_rom
#print axioms Lumii.Driver.Build.rom_runs
#print axioms Lumii.Driver.Build.unit_rom

/-! ### Sparse unit-ball search and prescribed translation -/

#check Lumii.Localize.mass_bounds
#check Lumii.Localize.budget_upper
#print axioms Lumii.Localize.mass_bounds
#print axioms Lumii.Localize.work_bound
#print axioms Lumii.Localize.optimum
#print axioms Lumii.Localize.result_weight
#print axioms Lumii.Localize.schedule_bound
#print axioms Lumii.Localize.budget_upper

#print axioms Lumii.Localize.box_size
#print axioms Lumii.Localize.box_bound

#check Lumii.Localize.budget_lower
#check Lumii.Localize.budget_script_lower
#print axioms Lumii.Localize.budget_lower
#print axioms Lumii.Localize.budget_script_lower

#print axioms Lumii.Localize.feasible
#print axioms Lumii.Localize.count
#print axioms Lumii.Localize.rest_length

#print axioms Lumii.Localize.sorting_linear
#print axioms Lumii.Localize.work_linear
#print axioms Lumii.Localize.sorts_sum
#print axioms Lumii.Localize.step_work

#check Lumii.Localize.family_stable
#print axioms Lumii.Localize.windows_stable
#print axioms Lumii.Localize.leaves_stable
#print axioms Lumii.Localize.family_stable

#print axioms Lumii.Localize.family_cover
#print axioms Lumii.Localize.family_nodup
#print axioms Lumii.Localize.family_multiplicity
#print axioms Lumii.Localize.family_bound
#print axioms Lumii.Localize.mass_lower

#print axioms Lumii.Localize.save_run
#print axioms Lumii.Localize.resume_run
#print axioms Lumii.Localize.loop_run

#print axioms Lumii.Localize.node_run
#print axioms Lumii.Localize.node_step

#check Lumii.Localize.peel_run
#print axioms Lumii.Localize.Peel.restore_step
#print axioms Lumii.Localize.Peel.nested
#print axioms Lumii.Localize.peel_run

#print axioms Lumii.Localize.Peel.start_step
#print axioms Lumii.Localize.Peel.turn_step
#print axioms Lumii.Localize.Peel.prepare_step

#print axioms Lumii.Localize.Peel.back_step
#print axioms Lumii.Localize.Peel.rows_unit_map

#print axioms Lumii.Localize.Peel.rows_cons
#print axioms Lumii.Localize.Peel.rows_append
#print axioms Lumii.Localize.Peel.rows_rev_cons
#print axioms Lumii.Localize.Peel.scan_step

#print axioms Lumii.Localize.Peel.Step.mono
#print axioms Lumii.Localize.Peel.Step.seq
#print axioms Lumii.Localize.Peel.ports_step
#print axioms Lumii.Localize.Peel.zero
#print axioms Lumii.Localize.Peel.more
#print axioms Lumii.Localize.Peel.choose

#check Lumii.Localize.weighted_run
#check Lumii.Localize.unit_run
#print axioms Lumii.Localize.generate_spec
#print axioms Lumii.Localize.weighted_run
#print axioms Lumii.Localize.unit_run

#check Lumii.Localize.rom_runs
#check Lumii.Localize.unit_rom
#print axioms Lumii.Localize.rom_runs
#print axioms Lumii.Localize.unit_rom

#check Lumii.Localize.count_stable
#print axioms Lumii.Localize.feasibleAt
#print axioms Lumii.Localize.scaled_dist
#print axioms Lumii.Localize.scaled_feasible
#print axioms Lumii.Localize.scaled_count
#print axioms Lumii.Localize.feasible_shift
#print axioms Lumii.Localize.feasible_stable
#print axioms Lumii.Localize.count_stable

#print axioms Lumii.Localize.begin_run
#print axioms Lumii.Localize.finish_run
#print axioms Lumii.Localize.root_run

#print axioms Lumii.Localize.script_run
#print axioms Lumii.Localize.script_cost

#print axioms Lumii.Localize.sorting

#check Lumii.Localize.sort_run
#print axioms Lumii.Localize.SortRows.chunks_run
#print axioms Lumii.Localize.SortRows.ordered_decorate
#print axioms Lumii.Localize.sort_run

#print axioms Lumii.Localize.SortRows.entries_length
#print axioms Lumii.Localize.SortRows.entries_order
#print axioms Lumii.Localize.SortRows.rows_entries
#print axioms Lumii.Localize.SortRows.compare_entries
#print axioms Lumii.Localize.SortRows.encode_rep
#print axioms Lumii.Localize.SortRows.decode_rep
#print axioms Lumii.Localize.SortRows.map_run

#print axioms Lumii.Localize.SortRows.ordered_flatMap

#print axioms Lumii.Localize.terminal_run

#check Lumii.Localize.translation_run
#check Lumii.Localize.translation_rom
#print axioms Lumii.Localize.translation_rows
#print axioms Lumii.Localize.translation_return
#print axioms Lumii.Localize.translation_score
#print axioms Lumii.Localize.translation_run
#print axioms Lumii.Localize.translation_rom

#check Lumii.Localize.tree_bound
#print axioms Lumii.Localize.tree_run
#print axioms Lumii.Localize.tree_bound

#check Lumii.Localize.triple_iff
#print axioms Lumii.Localize.triple_iff

#print axioms Lumii.Localize.ordered_perm
#print axioms Lumii.Localize.ordered_sorted
#print axioms Lumii.Localize.drop_gt
#print axioms Lumii.Localize.front_sublist
#print axioms Lumii.Localize.rest_sublist
#print axioms Lumii.Localize.front_le
#print axioms Lumii.Localize.mem_front
#print axioms Lumii.Localize.mem_rest
#print axioms Lumii.Localize.windows_mem
#print axioms Lumii.Localize.strips_mem
#print axioms Lumii.Localize.strips_subset
#print axioms Lumii.Localize.strips_nodup
#print axioms Lumii.Localize.strips_length_le
#print axioms Lumii.Localize.strips_cover
#print axioms Lumii.Localize.windows_length_sum
#print axioms Lumii.Localize.strips_length_sum
#print axioms Lumii.Localize.strips_multiplicity

#print axioms Lumii.Localize.result_spec

/-! ### Joint depth and subset bounds, exact filters and implicit matching -/

#print axioms Lumii.Localize.Tournament.tree_spec

#print axioms Lumii.Localize.blocks

#print axioms Lumii.Localize.wide_size
#print axioms Lumii.Localize.wide_bound

#print axioms Lumii.Localize.isolated_bound

#print axioms Lumii.Localize.Tournament.fill_spec
#print axioms Lumii.Localize.Tournament.consume_scan
#print axioms Lumii.Localize.Implicit.stage_consume

#print axioms Lumii.Localize.Implicit.Cursor.peek_leaf
#print axioms Lumii.Localize.Implicit.Cursor.peek_expand
#print axioms Lumii.Localize.Implicit.Cursor.expand_pair
#print axioms Lumii.Localize.Implicit.Cursor.expand_pop
#print axioms Lumii.Localize.Implicit.Cursor.nodes_expand
#print axioms Lumii.Localize.Implicit.Cursor.visits_expand
#print axioms Lumii.Localize.Implicit.Cursor.reads_iff
#print axioms Lumii.Localize.Implicit.Cursor.expand_fill
#print axioms Lumii.Localize.Implicit.Cursor.expand_start
#print axioms Lumii.Localize.Implicit.Cursor.fill_perfect
#print axioms Lumii.Localize.Implicit.Cursor.pop_perfect
#print axioms Lumii.Localize.Implicit.Cursor.exact_visits
#print axioms Lumii.Localize.Implicit.Cursor.stage

#check Lumii.Localize.diagonal_reorder
#print axioms Lumii.Localize.diagonal_count
#print axioms Lumii.Localize.diagonal_reorder
#print axioms Lumii.Localize.encoded_budget

#print axioms Lumii.Localize.singleJob_retains
#print axioms Lumii.Localize.exists_selection
#print axioms Lumii.Localize.filtered_maximum
#print axioms Lumii.Localize.all_retains
#print axioms Lumii.Localize.large_retains
#print axioms Lumii.Localize.union_retains

#print axioms Lumii.Localize.greedy_labels
#print axioms Lumii.Localize.greedy_perm
#print axioms Lumii.Localize.greedy_spec
#print axioms Lumii.Localize.greedy_gap
#print axioms Lumii.Localize.greedy_separated

#print axioms Lumii.Localize.grouped_windows
#print axioms Lumii.Localize.grouped_strips
#print axioms Lumii.Localize.strips_tied

#check Lumii.Localize.Implicit.Cursor.emit_groups
#print axioms Lumii.Localize.Implicit.Cursor.pull_of_fill
#print axioms Lumii.Localize.Implicit.Cursor.emit_of_consume
#print axioms Lumii.Localize.Implicit.Cursor.emit_groups

#check Lumii.Localize.jobs_attained
#print axioms Lumii.Localize.scaled_hits
#print axioms Lumii.Localize.jobs_retain
#print axioms Lumii.Localize.jobs_optimal
#print axioms Lumii.Localize.jobs_attained

#check Lumii.Localize.joint_upper
#check Lumii.Localize.joint_lower
#print axioms Lumii.Localize.joint_upper
#print axioms Lumii.Localize.joint_lower

#print axioms Lumii.Localize.joint_size

#check Lumii.Localize.Implicit.leaf_runs
#print axioms Lumii.Localize.Implicit.leaf_runs

#print axioms Lumii.Localize.family_cover_span
#print axioms Lumii.Localize.family_box
#print axioms Lumii.Localize.bill_by_boxes

#print axioms Lumii.Localize.count_cap

#print axioms Lumii.Localize.Implicit.keys_cover
#print axioms Lumii.Localize.Implicit.keys_box
#print axioms Lumii.Localize.Implicit.keys_bill
#print axioms Lumii.Localize.Implicit.pair_count

#check Lumii.Localize.Implicit.root_cost
#print axioms Lumii.Localize.Implicit.stage
#print axioms Lumii.Localize.Implicit.route_perm
#print axioms Lumii.Localize.Implicit.start_spec
#print axioms Lumii.Localize.Implicit.online_perm
#print axioms Lumii.Localize.Implicit.route_width
#print axioms Lumii.Localize.Implicit.root_cost

#print axioms Lumii.Localize.clique_subset_core
#print axioms Lumii.Localize.peel_core
#print axioms Lumii.Localize.core_hits

#check Lumii.Localize.promised_decision
#check Lumii.Localize.promised_hyperplane
#check Lumii.Localize.promised_count_exponent
#check Lumii.Localize.promised_location_exponent
#check Lumii.Localize.promised_count_log
#check Lumii.Localize.promised_location_log
#print axioms Lumii.Localize.promised_count_adapter
#print axioms Lumii.Localize.promised_location_adapter
#print axioms Lumii.Localize.promised_decision
#print axioms Lumii.Localize.promised_hyperplane
#print axioms Lumii.Localize.promised_count_exponent
#print axioms Lumii.Localize.promised_location_exponent
#print axioms Lumii.Localize.promised_count_log
#print axioms Lumii.Localize.promised_location_log

#print axioms Lumii.Localize.queue_step
#print axioms Lumii.Localize.queue_shrinks
#print axioms Lumii.Localize.queue_consumption

#print axioms Lumii.Localize.Implicit.shared_size
#print axioms Lumii.Localize.Implicit.mem_cursor
#print axioms Lumii.Localize.Implicit.cursor_sorted
#print axioms Lumii.Localize.Implicit.runs_spec
#print axioms Lumii.Localize.Implicit.merged_windows

#print axioms Lumii.Localize.snap_exists
#print axioms Lumii.Localize.snap_injective
#print axioms Lumii.Localize.snap_separated

#print axioms Lumii.Localize.six_in_span
#print axioms Lumii.Localize.stream_bound

#print axioms Lumii.Localize.Implicit.stem_injective
#print axioms Lumii.Localize.Implicit.decode_stem
#print axioms Lumii.Localize.Implicit.roots_card
#print axioms Lumii.Localize.Implicit.roots_active
#print axioms Lumii.Localize.Implicit.flat_perm
#print axioms Lumii.Localize.Implicit.scan_perm
#print axioms Lumii.Localize.Implicit.batches_perm
#print axioms Lumii.Localize.Implicit.perm_properties
#print axioms Lumii.Localize.Implicit.batches_bill
#print axioms Lumii.Localize.Implicit.solve_spec
#print axioms Lumii.Localize.Implicit.matching

#print axioms Lumii.Localize.Implicit.roll_visits
#print axioms Lumii.Localize.Implicit.loads_bound
#print axioms Lumii.Localize.Implicit.width_bound

#check Lumii.Localize.Implicit.traversal_cost
#print axioms Lumii.Localize.Implicit.live_bound
#print axioms Lumii.Localize.Implicit.events_bound
#print axioms Lumii.Localize.Implicit.traversal_cost

#print axioms Lumii.Localize.Tournament.peek_valid
#print axioms Lumii.Localize.Tournament.pair_valid
#print axioms Lumii.Localize.Tournament.pop
#print axioms Lumii.Localize.Tournament.drains

#print axioms Lumii.Localize.Implicit.mem_children
#print axioms Lumii.Localize.Implicit.disjoint_children
#print axioms Lumii.Localize.Implicit.next_active
#print axioms Lumii.Localize.Implicit.full_step
#print axioms Lumii.Localize.Implicit.roll_active
#print axioms Lumii.Localize.Implicit.roll_merge
#print axioms Lumii.Localize.Implicit.width_step

#check Lumii.Localize.Implicit.search
#print axioms Lumii.Localize.Implicit.rescan
#print axioms Lumii.Localize.Implicit.search

#check Lumii.Localize.Implicit.visit_online
#print axioms Lumii.Localize.Implicit.visit_route
#print axioms Lumii.Localize.Implicit.visit_online

#print axioms Lumii.Localize.sweep_covered

/-! ### Indexed traversal and store reuse across local matching calls -/

#print axioms Lumii.Localize.Implicit.Addressed.tag_nodes
#print axioms Lumii.Localize.Implicit.Addressed.tag_peek
#print axioms Lumii.Localize.Implicit.Addressed.tag_pair
#print axioms Lumii.Localize.Implicit.Addressed.tag_pop
#print axioms Lumii.Localize.Implicit.Addressed.tag_visits
#print axioms Lumii.Localize.Implicit.Addressed.tag_fill
#print axioms Lumii.Localize.Implicit.Addressed.tag_start
#print axioms Lumii.Localize.Implicit.Addressed.tag_pull
#print axioms Lumii.Localize.Implicit.Addressed.tag_emit

#check Lumii.Localize.Implicit.Addressed.walk_eq_online
#print axioms Lumii.Localize.Implicit.Addressed.pull_unique
#print axioms Lumii.Localize.Implicit.Addressed.emit_unique
#print axioms Lumii.Localize.Implicit.Addressed.walk_unique
#print axioms Lumii.Localize.Implicit.Addressed.walk_eq_online

#print axioms Lumii.Localize.Implicit.Addressed.tables_length
#print axioms Lumii.Localize.Implicit.Addressed.walk_of_visit
#print axioms Lumii.Localize.Implicit.Addressed.initial_eq
#print axioms Lumii.Localize.Implicit.Addressed.walk_online

#check Lumii.Localize.Implicit.Addressed.search
#print axioms Lumii.Localize.Implicit.Addressed.slots_le
#print axioms Lumii.Localize.Implicit.Addressed.work_le
#print axioms Lumii.Localize.Implicit.Addressed.scratch_le
#print axioms Lumii.Localize.Implicit.Addressed.peak_le
#print axioms Lumii.Localize.Implicit.Addressed.search

#check Lumii.Localize.Implicit.chain_exists
#print axioms Lumii.Localize.Implicit.chain_exists
#print axioms Lumii.Localize.Implicit.chain_unique

#check Lumii.Localize.Implicit.common_width
#print axioms Lumii.Localize.Implicit.local_size
#print axioms Lumii.Localize.Implicit.report_size
#print axioms Lumii.Localize.Implicit.common_width

#print axioms Lumii.Localize.Implicit.decode_local
#print axioms Lumii.Localize.Implicit.decode_report
#print axioms Lumii.Localize.Implicit.displacementRows_eq

#check Lumii.Localize.Implicit.Addressed.fetch_stamp
#print axioms Lumii.Localize.Implicit.Addressed.table_size
#print axioms Lumii.Localize.Implicit.Addressed.fetch_stamp
#print axioms Lumii.Localize.Implicit.Addressed.stamp_address
#print axioms Lumii.Localize.Implicit.Addressed.tip_decode

#check Lumii.Driver.Addressed.Primitive.Flat.Exchange.call_exists
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.call_traffic
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.call_exists
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.call_unique

#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.readback_eq
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.readAddresses_length
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.readAddresses_nodup
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.readAddresses_lt

#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reload_tmp
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reload_addr
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reloadWrites_length
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reloadWrites_nodup
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reload_mem_unwritten
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reload_mem_written
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reloadWrites_lt
#print axioms Lumii.Driver.Addressed.Primitive.Flat.Exchange.reload_represents

#check Lumii.Localize.Implicit.Addressed.sequential_search
#check Lumii.Localize.Implicit.Addressed.sequential_unique
#print axioms Lumii.Localize.Implicit.Addressed.sequential_search
#print axioms Lumii.Localize.Implicit.Addressed.sequential_unique

#print axioms Lumii.Localize.Implicit.prefixes_length
#print axioms Lumii.Localize.Implicit.prefixes_set
#print axioms Lumii.Localize.Implicit.childrenList_eq
#print axioms Lumii.Localize.Implicit.siblings_missing
#print axioms Lumii.Localize.Implicit.pick_total
#print axioms Lumii.Localize.Implicit.siblings_total
#print axioms Lumii.Localize.Implicit.scan_work

#check Lumii.Localize.Implicit.Slice.probe_build
#print axioms Lumii.Localize.Implicit.Slice.dir_size
#print axioms Lumii.Localize.Implicit.Slice.pool_build
#print axioms Lumii.Localize.Implicit.Slice.pool_size
#print axioms Lumii.Localize.Implicit.Slice.probe_build

#check Lumii.Localize.Implicit.online_volume
#print axioms Lumii.Localize.Implicit.online_volume

/-! ### Streaming controller -/

#print axioms Lumii.Localize.Implicit.Addressed.Flow.load_cons
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.single
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.join
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.mono
#print axioms Lumii.Localize.Implicit.Addressed.Flow.nodes_pop
#print axioms Lumii.Localize.Implicit.Addressed.Flow.nodes_pull

#check Lumii.Localize.Implicit.Addressed.Flow.window_path
#print axioms Lumii.Localize.Implicit.Addressed.Flow.window_path

#check Lumii.Localize.Implicit.Addressed.Flow.walk_path
#print axioms Lumii.Localize.Implicit.Addressed.Flow.walk_path

#check Lumii.Localize.Implicit.Addressed.Flow.Step.unique
#check Lumii.Localize.Implicit.Addressed.Flow.Path.halt_unique
#check Lumii.Localize.Implicit.Addressed.Flow.Path.prefix_bound
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.unique
#print axioms Lumii.Localize.Implicit.Addressed.Flow.no_step_halt
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.halt_unique
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.prefix_bound

#check Lumii.Localize.Implicit.Addressed.Flow.Path.fits
#print axioms Lumii.Localize.Implicit.Addressed.Flow.visits_bounds
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.scratch_le
#print axioms Lumii.Localize.Implicit.Addressed.Flow.call_scan_bounds
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.traffic_le
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.events_pos
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.space_le
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.fits

#check Lumii.Localize.Implicit.Addressed.Flow.Path.continuation
#check Lumii.Localize.Implicit.Addressed.Flow.Path.progress
#check Lumii.Localize.Implicit.Addressed.Flow.streaming_search
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.continuation
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.progress
#print axioms Lumii.Localize.Implicit.Addressed.Flow.streaming_search

/-! ### Localize extensions: PairPacking, Progression, Spaced, SpacedWalk, SharedThreshold, RawStreaming, Release, WidthTables, Widths -/

#check Lumii.Localize.Implicit.pair_neighbours
#check Lumii.Localize.Implicit.rooted_triples
#check Lumii.Localize.Implicit.pair_triples
#print axioms Lumii.Localize.Implicit.pair_neighbours
#print axioms Lumii.Localize.Implicit.rooted_triples
#print axioms Lumii.Localize.Implicit.pair_triples
#print axioms Lumii.Localize.Implicit.pair_count_64

#check Lumii.Localize.Implicit.progression_count
#print axioms Lumii.Localize.Implicit.progression_count

#check Lumii.Localize.Implicit.spaced_count
#print axioms Lumii.Localize.Implicit.spacedP_separated
#print axioms Lumii.Localize.Implicit.spacedQ_separated
#print axioms Lumii.Localize.Implicit.spaced_shifts_first_gap
#print axioms Lumii.Localize.Implicit.spaced_shifts_dist
#print axioms Lumii.Localize.Implicit.spaced_count
#print axioms Lumii.Localize.Implicit.spaced_leaf_card_le_one
#print axioms Lumii.Localize.Implicit.spaced_leaf_length_le_one

#check Lumii.Localize.Implicit.spaced_family_eq
#check Lumii.Localize.Implicit.spaced_walk_lengths
#check Lumii.Localize.Implicit.spaced_greedy_walk
#print axioms Lumii.Localize.Implicit.spaced_family_eq
#print axioms Lumii.Localize.Implicit.spaced_online_eq
#print axioms Lumii.Localize.Implicit.spaced_online_lengths
#print axioms Lumii.Localize.Implicit.spaced_walk_lengths
#print axioms Lumii.Localize.Implicit.spaced_greedy_walk

#check Lumii.Localize.SharedRun.optimal
#check Lumii.Localize.jobs_shared_optimal
#check Lumii.Localize.jobs_shared_attained
#print axioms Lumii.Localize.SharedRun.invariant
#print axioms Lumii.Localize.SharedRun.optimal
#print axioms Lumii.Localize.exists_sharedRun
#print axioms Lumii.Localize.jobs_shared_optimal
#print axioms Lumii.Localize.jobs_shared_attained

#check Lumii.Localize.Implicit.Addressed.Flow.raw_streaming_search
#print axioms Lumii.Localize.Implicit.Addressed.Flow.raw_streaming_search

#check Lumii.Localize.Implicit.Addressed.Flow.Path.withRelease
#check Lumii.Localize.Implicit.Addressed.Flow.empty_enter_done
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.release_le
#print axioms Lumii.Localize.Implicit.Addressed.Flow.ReleasePath.erase
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.withRelease
#print axioms Lumii.Localize.Implicit.Addressed.Flow.empty_enter_done

#print axioms Lumii.Localize.Implicit.Addressed.Flow.prefix_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.pick_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.child_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.pool_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.probe_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.fetch_width

#check Lumii.Localize.Implicit.Addressed.Flow.window_width
#check Lumii.Localize.Implicit.Addressed.Flow.Path.widths
#print axioms Lumii.Localize.Implicit.Addressed.Flow.peek_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.pair_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.pop_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.fill_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.start_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.window_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.LevelWidth.tail
#print axioms Lumii.Localize.Implicit.Addressed.Flow.LevelWidth.pool
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Step.preserve_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.preserve_width
#print axioms Lumii.Localize.Implicit.Addressed.Flow.Path.widths

/-! ### Localize extensions: CostCap, CostCircle, CostDisk, CostFrontier, CostKeys, CostRim, DistanceFilter, NearAsymptotic, NearBoxes, NearCount, NearJobs, NearMenu, NearNormal, NearOne, NearOpt, NearPerturb, NearQuotas, NearSize, NearSupport, NearTight, NearUpper, OfferChart, OfferEdge, OfferInt, OfferModel, OfferPlan, QuotaBatch, QuotaCap, QuotaCharge, QuotaExact, QuotaFeed, QuotaOnline, QuotaPairs, QuotaPlace, QuotaPlane, QuotaScan, QuotaSparse, QuotaSphere, QuotaStore, QuotaTable, RadicalOrder, Skew, SkewPolynomial, SkewRank, SkewTriangular, TiltBound, TiltCount, TiltCover, TiltData, TiltForms, TiltGrid, TiltLower, TiltRational, TiltScale, TiltSeed, TiltSites, TiltSize -/

#print axioms Lumii.Localize.Profile.cap_connected

#print axioms Lumii.Localize.Profile.rim_inner
#print axioms Lumii.Localize.Profile.rimPeak_unit
#print axioms Lumii.Localize.Profile.circle_descent

#print axioms Lumii.Localize.Profile.sphere_distance
#print axioms Lumii.Localize.Profile.diskPeak_zero
#print axioms Lumii.Localize.Profile.disk_descent

#print axioms Lumii.Localize.Profile.to_boundary
#print axioms Lumii.Localize.Profile.ball_boundary

#print axioms Lumii.Localize.Profile.rim_project
#print axioms Lumii.Localize.Profile.distinct_keys

#print axioms Lumii.Localize.Profile.peak_spec
#print axioms Lumii.Localize.Profile.cap_boundary

#check Lumii.Localize.Nearest.distanceFilter
#print axioms Lumii.Localize.Nearest.distanceFilter
#print axioms Lumii.Localize.Nearest.distanceFilter_bound
#print axioms Lumii.Localize.Nearest.distanceFilter_int64

#check Lumii.Localize.Nearest.contrast_upper
#check Lumii.Localize.Nearest.orthant_upper
#print axioms Lumii.Localize.Nearest.contrast_upper
#print axioms Lumii.Localize.Nearest.orthant_upper

#check Lumii.Localize.Nearest.ProfileCert.exact
#print axioms Lumii.Localize.Nearest.ProfileCert.bound
#print axioms Lumii.Localize.Nearest.ProfileCert.global_bound
#print axioms Lumii.Localize.Nearest.ProfileCert.exact

#print axioms Lumii.Localize.Nearest.shallow_finite
#print axioms Lumii.Localize.Nearest.shallow_bound

#print axioms Lumii.Localize.Nearest.candidates_finite
#print axioms Lumii.Localize.Nearest.score_le_hits
#print axioms Lumii.Localize.Nearest.candidates_dominate
#print axioms Lumii.Localize.Nearest.exists_winner
#print axioms Lumii.Localize.Nearest.nearest_mem_candidates
#print axioms Lumii.Localize.Nearest.winner_iff

#print axioms Lumii.Localize.Nearest.Support.unique
#print axioms Lumii.Localize.Nearest.menu_finite
#print axioms Lumii.Localize.Nearest.menu_dominates

#check Lumii.Localize.Nearest.normal_gap
#print axioms Lumii.Localize.Nearest.normal_gap
#print axioms Lumii.Localize.Nearest.normal_certificate
#print axioms Lumii.Localize.Nearest.distant_disjoint

#check Lumii.Localize.Nearest.one_miss
#print axioms Lumii.Localize.Nearest.one_miss

#print axioms Lumii.Localize.Nearest.caught_unit
#print axioms Lumii.Localize.Nearest.menu_dominance
#print axioms Lumii.Localize.Nearest.exists_optimal
#print axioms Lumii.Localize.Nearest.Optimal.mem_menu
#print axioms Lumii.Localize.Nearest.missed_weight

#check Lumii.Localize.Nearest.quota_sandwich
#check Lumii.Localize.Nearest.stable_jump
#print axioms Lumii.Localize.Nearest.quota_sandwich
#print axioms Lumii.Localize.Nearest.stable_jump

#check Lumii.Localize.Nearest.nearest_quota_mem
#check Lumii.Localize.Nearest.job_answers
#print axioms Lumii.Localize.Nearest.nearest_quota_mem
#print axioms Lumii.Localize.Nearest.job_dominates
#print axioms Lumii.Localize.Nearest.job_answers

#check Lumii.Localize.Nearest.menu_size
#print axioms Lumii.Localize.Nearest.menu_size
#print axioms Lumii.Localize.Nearest.Support.affineIndependent_triple

#print axioms Lumii.Localize.Nearest.exists_near_support

#check Lumii.Localize.Nearest.binary_contrast_lower
#check Lumii.Localize.Nearest.cube_lower
#check Lumii.Localize.Nearest.near_full_minimum
#print axioms Lumii.Localize.Nearest.Represents.mono
#print axioms Lumii.Localize.Nearest.binary_contrast_lower
#print axioms Lumii.Localize.Nearest.cube_lower
#print axioms Lumii.Localize.Nearest.near_full_minimum

#print axioms Lumii.Localize.Nearest.shallow_forms
#print axioms Lumii.Localize.Nearest.bounded_forms
#print axioms Lumii.Localize.Nearest.nonnegative_forms

#print axioms Lumii.Localize.Profile.compile_seen
#print axioms Lumii.Localize.Profile.Complete.dominates

#print axioms Lumii.Localize.Profile.feature_accounts

#print axioms Lumii.Localize.Profile.evalInt_cast
#print axioms Lumii.Localize.Profile.offers_cast
#print axioms Lumii.Localize.Profile.feed_eq
#print axioms Lumii.Localize.Profile.intOffers_length

#print axioms Lumii.Localize.Profile.seen_map
#print axioms Lumii.Localize.Profile.seen_nonneg
#print axioms Lumii.Localize.Profile.caps_mono
#print axioms Lumii.Localize.Profile.balls_mono

#print axioms Lumii.Localize.Profile.mem_batch
#print axioms Lumii.Localize.Profile.plan_accounts

#print axioms Lumii.Localize.Profile.batch_dominates
#print axioms Lumii.Localize.Profile.batch_nonneg

#print axioms Lumii.Localize.Profile.framed_complete

#check Lumii.Localize.Profile.uniform_cost
#print axioms Lumii.Localize.Profile.sphereProfile_charge
#print axioms Lumii.Localize.Profile.placeProfile_charge
#print axioms Lumii.Localize.Profile.profile_cost
#print axioms Lumii.Localize.Profile.uniform_cost

#check Lumii.Localize.Profile.quota_exact
#check Lumii.Localize.Profile.quota_keys
#print axioms Lumii.Localize.Profile.runSlots_solves
#print axioms Lumii.Localize.Profile.quota_exact
#print axioms Lumii.Localize.Profile.quota_keys

#print axioms Lumii.Localize.Profile.runTable_eq
#print axioms Lumii.Localize.Profile.natOffers_length
#print axioms Lumii.Localize.Profile.natOffers_cast
#print axioms Lumii.Localize.Profile.runTable_spec

#check Lumii.Localize.Profile.pair_online_greedy
#print axioms Lumii.Localize.Profile.pair_online
#print axioms Lumii.Localize.Profile.pair_online_greedy

#check Lumii.Localize.Profile.pair_lookup
#print axioms Lumii.Localize.Profile.pair_exact
#print axioms Lumii.Localize.Profile.pair_lookup

#print axioms Lumii.Localize.Profile.place_complete
#print axioms Lumii.Localize.Profile.place_dominates

#print axioms Lumii.Localize.Profile.plane_complete

#print axioms Lumii.Localize.Profile.scan_length
#print axioms Lumii.Localize.Profile.scan_getD_eq_suffix
#print axioms Lumii.Localize.Profile.scan_eq_scanr_dropLast
#print axioms Lumii.Localize.Profile.answers_length
#print axioms Lumii.Localize.Profile.answers_getD_eq_lookup
#print axioms Lumii.Localize.Profile.answers_spec

#check Lumii.Localize.Profile.sparse_exact
#check Lumii.Localize.Profile.sparse_keys
#check Lumii.Localize.Profile.sparse_cost
#print axioms Lumii.Localize.Profile.batch_cost
#print axioms Lumii.Localize.Profile.sparse_exact
#print axioms Lumii.Localize.Profile.sparse_keys
#print axioms Lumii.Localize.Profile.sparse_cost

#print axioms Lumii.Localize.Profile.seen_weaken
#print axioms Lumii.Localize.Profile.cap_complete
#print axioms Lumii.Localize.Profile.sphere_complete

#print axioms Lumii.Localize.Profile.feed_trim
#print axioms Lumii.Localize.Profile.runSlots_eq
#print axioms Lumii.Localize.Profile.feed_in_range

#print axioms Lumii.Localize.Profile.lookup_spec

#check Lumii.Localize.Nearest.sign2_spec
#print axioms Lumii.Localize.Nearest.sign1_spec
#print axioms Lumii.Localize.Nearest.sign2_spec
#print axioms Lumii.Localize.Nearest.sign2_cancel_equal
#print axioms Lumii.Localize.Nearest.sign2_cancel_distinct
#print axioms Lumii.Localize.Nearest.radical_zero
#print axioms Lumii.Localize.Nearest.radical_negative

#check Lumii.Localize.Nearest.skew_pairs
#print axioms Lumii.Localize.Nearest.skew_pairs
#print axioms Lumii.Localize.Nearest.shallow_card

#print axioms Lumii.Localize.Nearest.polynomial_separation

#print axioms Lumii.Localize.Nearest.polynomial_rank

#print axioms Lumii.Localize.Nearest.triangular_bound

#print axioms Lumii.Localize.Tilt.neg_card

#print axioms Lumii.Localize.Tilt.subset_profile
#print axioms Lumii.Localize.Tilt.no_neg

#print axioms Lumii.Localize.Tilt.covers_profile

#print axioms Lumii.Localize.Tilt.profile_size
#print axioms Lumii.Localize.Tilt.profile_injective
#print axioms Lumii.Localize.Tilt.common_size
#print axioms Lumii.Localize.Tilt.common_subset
#print axioms Lumii.Localize.Tilt.tag_card
#print axioms Lumii.Localize.Tilt.pick_card

#print axioms Lumii.Localize.Tilt.distinguish

#print axioms Lumii.Localize.Tilt.exact_profile
#print axioms Lumii.Localize.Tilt.grid_bound

#print axioms Lumii.Localize.Tilt.contrast_lower

#print axioms Lumii.Localize.Tilt.sites_injective
#print axioms Lumii.Localize.Tilt.sites_rational

#print axioms Lumii.Localize.Tilt.pythagoras
#print axioms Lumii.Localize.Tilt.scale_A
#print axioms Lumii.Localize.Tilt.scale_H
#print axioms Lumii.Localize.Tilt.scale_R
#print axioms Lumii.Localize.Tilt.scale_gap
#print axioms Lumii.Localize.Tilt.margin
#print axioms Lumii.Localize.Tilt.tilt

#print axioms Lumii.Localize.Tilt.seed_count

#print axioms Lumii.Localize.Tilt.point_zero
#print axioms Lumii.Localize.Tilt.point_succ
#print axioms Lumii.Localize.Tilt.radius_pos
#print axioms Lumii.Localize.Tilt.padVal_range
#print axioms Lumii.Localize.Tilt.in_ball
#print axioms Lumii.Localize.Tilt.norm_point

#print axioms Lumii.Localize.Tilt.grid_size

/-! ## Project examples and compatibility names (not catalogue entries) -/

#print axioms MaxCover.NearestSpec.represents_statement
#print axioms MaxCover.NearestSpec.near_full_minimum_statement
#print axioms MaxCover.NearestSpec.cube_lower_statement
#print axioms MaxCover.NearestSpec.one_miss_statement
#print axioms MaxCover.NearestSpec.nearest_quota_mem_statement
#print axioms MaxCover.NearestSpec.job_answers_statement
#print axioms MaxCover.NearestSpec.k_zero
#print axioms MaxCover.NearestSpec.k_all
#print axioms MaxCover.NearestSpec.one_miss_planar
#print axioms MaxCover.NearestSpec.zero_quota
#print axioms MaxCover.NearestSpec.empty_quota
#print axioms MaxCover.NearestSpec.no_votes
#print axioms MaxCover.NearestSpec.separation_300_001
#print axioms MaxCover.NearestSpec.stable_jump_300_0001

#check MaxCover.FlowSpec.stream_overlap
#check MaxCover.FlowSpec.stream_drop
#check MaxCover.FlowSpec.empty_halt
#print axioms MaxCover.FlowSpec.retained_overlap
#print axioms MaxCover.FlowSpec.resume_overlap
#print axioms MaxCover.FlowSpec.drop_at_two
#print axioms MaxCover.FlowSpec.take_at_four
#print axioms MaxCover.FlowSpec.stream_overlap
#print axioms MaxCover.FlowSpec.stream_drop
#print axioms MaxCover.FlowSpec.empty_to_report
#print axioms MaxCover.FlowSpec.empty_halt

#print axioms MaxCover.AddressSpec.shared_slices
#print axioms MaxCover.AddressSpec.reversed_labels

#check MaxCover.ExteriorSpec.exterior
#print axioms MaxCover.ExteriorSpec.six_sites
#print axioms MaxCover.ExteriorSpec.cap_test
#print axioms MaxCover.ExteriorSpec.large_coordinate
#print axioms MaxCover.ExteriorSpec.strict_cap
#print axioms MaxCover.ExteriorSpec.exterior
#print axioms MaxCover.ExteriorSpec.chosen_exterior

#check MaxCover.ReuseSpec.two_calls
#print axioms MaxCover.ReuseSpec.jump_call
#print axioms MaxCover.ReuseSpec.no_later_stop
#print axioms MaxCover.ReuseSpec.two_calls

#print axioms MaxCover.JointSpec.planar
#print axioms MaxCover.JointSpec.spatial
#print axioms MaxCover.JointSpec.zero_budget

#print axioms MaxCover.FilterSpec.family_eq
#print axioms MaxCover.FilterSpec.large_eq
#print axioms MaxCover.FilterSpec.union_eq
#print axioms MaxCover.FilterSpec.seed_hits
#print axioms MaxCover.FilterSpec.midpoint_hits
#print axioms MaxCover.FilterSpec.neighbors_eq
#print axioms MaxCover.FilterSpec.first_peel
#print axioms MaxCover.FilterSpec.core_eq
#print axioms MaxCover.FilterSpec.no_three

#print axioms MaxCover.ImplicitSpec.empty
#print axioms MaxCover.ImplicitSpec.compressed_prefix
#print axioms MaxCover.ImplicitSpec.repeated_child
#print axioms MaxCover.ImplicitSpec.identity_labels
#print axioms MaxCover.ImplicitSpec.closed_boundary
#print axioms MaxCover.ImplicitSpec.independent_permutations
#print axioms MaxCover.ImplicitSpec.queue_outer_eof
#print axioms MaxCover.ImplicitSpec.queue_inner_eof
#print axioms MaxCover.ImplicitSpec.tournament_ties

#check MaxCover.WindowSpec.closed_overlap
#print axioms MaxCover.WindowSpec.stable_xy
#print axioms MaxCover.WindowSpec.closed_overlap
#print axioms MaxCover.WindowSpec.empty
#print axioms MaxCover.WindowSpec.isolated
#print axioms MaxCover.WindowSpec.peel_suffix

#check MaxCover.LocalizeSpec.split_tie
#print axioms MaxCover.LocalizeSpec.empty_unit
#print axioms MaxCover.LocalizeSpec.coincident
#print axioms MaxCover.LocalizeSpec.tangent_unit
#print axioms MaxCover.LocalizeSpec.zero_weights_first
#print axioms MaxCover.LocalizeSpec.split_tie

#print axioms MaxCover.GeneratedSpec.empty_unit
#print axioms MaxCover.GeneratedSpec.tangent_unit
#print axioms MaxCover.GeneratedSpec.signed_boundary
#print axioms MaxCover.GeneratedSpec.zero_weights_first

#print axioms MaxCover.PlotSpec.empty_chosen
#print axioms MaxCover.PlotSpec.empty_drawing
#print axioms MaxCover.PlotSpec.empty_done
#print axioms MaxCover.PlotSpec.empty_run
#print axioms MaxCover.PlotSpec.odd_external_tangent
#print axioms MaxCover.PlotSpec.odd_sites
#print axioms MaxCover.PlotSpec.odd_header
#print axioms MaxCover.PlotSpec.odd_frame
#print axioms MaxCover.PlotSpec.odd_chosen_nonempty
#print axioms MaxCover.PlotSpec.odd_contact_on_cut
#print axioms MaxCover.PlotSpec.odd_done
#print axioms MaxCover.PlotSpec.odd_run

#print axioms MaxCover.RawSpec.two_pivot_predicates
#print axioms MaxCover.RawSpec.keys_distinct
#print axioms MaxCover.RawSpec.captured_key_matters
#print axioms MaxCover.RawSpec.two_key_rows
#print axioms MaxCover.RawSpec.empty_rows
#print axioms MaxCover.RawSpec.two_key_run

#check MaxCover.PrimitiveSpec.scalar_le_tie
#print axioms MaxCover.PrimitiveSpec.scalar_le_height
#print axioms MaxCover.PrimitiveSpec.scalar_le_fetch
#print axioms MaxCover.PrimitiveSpec.scalar_le_tie_branch
#print axioms MaxCover.PrimitiveSpec.scalar_le_tie
#print axioms MaxCover.PrimitiveSpec.div_by_zero
#print axioms MaxCover.PrimitiveSpec.negative_root
#print axioms MaxCover.PrimitiveSpec.add_underflow
#print axioms MaxCover.PrimitiveSpec.pop_empty
#print axioms MaxCover.PrimitiveSpec.push_last
#check MaxCover.RawMatchingSpec.singleton_and_empty
#print axioms MaxCover.RawMatchingSpec.scaled_boundary
#print axioms MaxCover.RawMatchingSpec.singleton_and_empty
#print axioms MaxCover.RawMatchingSpec.crossed_and_empty
#check MaxCover.Exterior.exterior_witness
#print axioms MaxCover.Exterior.exterior_witness
#check MaxCover.Incidence.empty
#check MaxCover.Incidence.line
#print axioms MaxCover.Incidence.empty
#print axioms MaxCover.Incidence.line
#check MaxCover.FourPoints.seven
#print axioms MaxCover.FourPoints.incidence
#print axioms MaxCover.FourPoints.seven
#check MaxCover.Triangle.triangle_run
#print axioms MaxCover.Triangle.triangle_spec
#print axioms MaxCover.Triangle.triangle_run
#check MaxCover.EndpointSpec.planar_threshold
#print axioms MaxCover.EndpointSpec.planar_threshold
#print axioms MaxCover.EndpointSpec.strict_threshold
#print axioms MaxCover.EndpointSpec.small_grid
#check MaxCover.PlanarSpec.solver_eq_touch
#print axioms MaxCover.PlanarSpec.unique_touch
#print axioms MaxCover.PlanarSpec.solver_regression
#print axioms MaxCover.PlanarSpec.solver_eq_touch
#print axioms MaxCover.PlanarSpec.walk_actual
#print axioms MaxCover.SphereSpec.walk_place
#print axioms MaxCover.SphereSpec.lift_bound
#print axioms MaxCover.SphereSpec.north_score
#print axioms MaxCover.SphereSpec.planar_witness
#print axioms MaxCover.SphereSpec.planar_max
#print axioms MaxCover.SphereSpec.fin_place
#print axioms MaxCover.SphereSpec.empty_place
#print axioms MaxCover.SphereSpec.boundary_score
#print axioms MaxCover.SphereSpec.origin_score

#print MaxCover.Feasible
#print MaxCover.compact_expansion_preserves_all_subsets
#print axioms MaxCover.feasible_becomes_strict
#print axioms MaxCover.fixed_subset_expansion
#print axioms MaxCover.compact_expansion_preserves_all_subsets
#print axioms MaxCover.certificate_from_preserved_feasibility

#check MaxCover.CuttingSpec.cutoff_trace
#print axioms MaxCover.CuttingSpec.keys_card
#print axioms MaxCover.CuttingSpec.positive
#print axioms MaxCover.CuttingSpec.winner
#print axioms MaxCover.CuttingSpec.cutoff_trace
#check MaxCover.CuttingSpec.fast_cutoff_trace
#print axioms MaxCover.CuttingSpec.fast_cutoff_trace
#check MaxCover.Concentric.outer_rim
#print axioms MaxCover.Concentric.outer_rim

#check MaxCover.Consensus.triple
#check MaxCover.Consensus.no_four
#check MaxCover.Consensus.optimum
#print axioms MaxCover.Consensus.triple
#print axioms MaxCover.Consensus.no_four
#print axioms MaxCover.Consensus.optimum

#check MaxCover.MatchingSpec.boundary_collision
#check MaxCover.MatchingSpec.crossed_beats_prescribed
#print axioms MaxCover.MatchingSpec.boundary_collision
#print axioms MaxCover.MatchingSpec.crossed_beats_prescribed

#check MaxCover.RepairSpec.empty
#check MaxCover.RepairSpec.crossed_tie
#print axioms MaxCover.RepairSpec.empty
#print axioms MaxCover.RepairSpec.crossed_tie

#check MaxCover.BoundarySpec.optimal_origin
#check MaxCover.BoundarySpec.weighted_machine_boundary
#check MaxCover.BoundarySpec.signed_optimal_iff
#print axioms MaxCover.BoundarySpec.optimal_origin
#print axioms MaxCover.BoundarySpec.weighted_machine_boundary
#print axioms MaxCover.BoundarySpec.signed_optimal_iff

#check MaxCover.SignedSpec.signed_machine_boundary
#print axioms MaxCover.SignedSpec.signed_machine_boundary

#check MaxCover.OracleSpec.singleton
#print axioms MaxCover.OracleSpec.singleton

#check MaxCover.ArraySpec.scalar_le_four
#check MaxCover.ArraySpec.scalar_le_three_stalls
#check MaxCover.ArraySpec.pop_last_empty_jumps
#check MaxCover.ArraySpec.push_last_nonzero_depth
#print axioms MaxCover.ArraySpec.scalar_le_four
#print axioms MaxCover.ArraySpec.scalar_le_three_stalls
#print axioms MaxCover.ArraySpec.pop_last_empty_jumps
#print axioms MaxCover.ArraySpec.push_last_nonzero_depth
#check MaxCover.PortSpec.scalar_le_reads
#check MaxCover.PortSpec.scalar_le_commit_and_hold
#check MaxCover.PortSpec.empty_runsOn
#check MaxCover.PortSpec.empty_port_runs
#print axioms MaxCover.PortSpec.scalar_le_reads
#print axioms MaxCover.PortSpec.scalar_le_commit_and_hold
#print axioms MaxCover.PortSpec.empty_runsOn
#print axioms MaxCover.PortSpec.empty_port_runs

#check MaxCover.FlatSpec.empty_program
#check MaxCover.FlatSpec.duplicate_jumps
#check MaxCover.FlatSpec.guarded_division
#check MaxCover.FlatSpec.zero_div_stuck
#check MaxCover.FlatTiming.scalar_le_tie_exact
#print axioms MaxCover.FlatSpec.empty_program
#print axioms MaxCover.FlatSpec.duplicate_jumps
#print axioms MaxCover.FlatSpec.guarded_division
#print axioms MaxCover.FlatSpec.zero_div_stuck
#print axioms MaxCover.FlatTiming.scalar_le_tie_exact

#check MaxCover.OrderedSpec.empty_bank_tie
#check MaxCover.OrderedSpec.empty_unit_ball
#print axioms MaxCover.OrderedSpec.empty_bank_tie
#print axioms MaxCover.OrderedSpec.empty_unit_ball

#check MaxCover.VoteSpec.coincident_box
#check MaxCover.VoteSpec.coincident_hits
#check MaxCover.VoteSpec.coincident_clamp
#check MaxCover.VoteSpec.coincident_stable_hits
#check MaxCover.VoteSpec.coincident_mean_hits
#check MaxCover.VoteSpec.coincident_stable_depth
#check MaxCover.VoteSpec.empty_box
#check MaxCover.VoteSpec.empty_clique
#check MaxCover.VoteSpec.empty_hits
#check MaxCover.VoteSpec.edge_pair_clique
#check MaxCover.VoteSpec.isolate_neighbors
#check MaxCover.VoteSpec.edge_peel_rest
#check MaxCover.VoteSpec.edge_peel
#check MaxCover.VoteSpec.edge_peel_rest_not_one
#check MaxCover.VoteSpec.edge_maximum
#print axioms MaxCover.VoteSpec.coincident_box
#print axioms MaxCover.VoteSpec.coincident_hits
#print axioms MaxCover.VoteSpec.coincident_clamp
#print axioms MaxCover.VoteSpec.coincident_stable_hits
#print axioms MaxCover.VoteSpec.coincident_mean_hits
#print axioms MaxCover.VoteSpec.coincident_stable_depth
#print axioms MaxCover.VoteSpec.empty_box
#print axioms MaxCover.VoteSpec.empty_clique
#print axioms MaxCover.VoteSpec.empty_hits
#print axioms MaxCover.VoteSpec.edge_pair_clique
#print axioms MaxCover.VoteSpec.isolate_neighbors
#print axioms MaxCover.VoteSpec.edge_peel_rest
#print axioms MaxCover.VoteSpec.edge_peel
#print axioms MaxCover.VoteSpec.edge_peel_rest_not_one
#print axioms MaxCover.VoteSpec.edge_maximum

#check MaxCover.PolarSpec.quarter_turn_action
#check MaxCover.PolarSpec.quarter_turn_vote
#check MaxCover.PolarSpec.transpose_quarter_turn_vote
#check MaxCover.PolarSpec.perturbed_turn_polar_vote
#print axioms MaxCover.PolarSpec.quarter_turn_action
#print axioms MaxCover.PolarSpec.quarter_turn_vote
#print axioms MaxCover.PolarSpec.transpose_quarter_turn_vote
#print axioms MaxCover.PolarSpec.perturbed_turn_polar_vote
