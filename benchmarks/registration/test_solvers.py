"""Deterministic exact-arithmetic checks for the registration benchmarks."""

import hashlib
import json
import random
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from operator import le, lt
from pathlib import Path

import clique
import depth


def squared_distance(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b))


def covered(rows, centre, radius, compare=le):
    return tuple(sorted(label for label, *p in rows
                        if compare(squared_distance(p, centre), radius ** 2)))


def all_pair_edges(points, squared_limit, compare=le):
    return {(i, j) for i, j in combinations(range(len(points)), 2)
            if compare(squared_distance(points[i], points[j]), squared_limit)}


def bit_graph(n, edges):
    graph = [0] * n
    for i, j in edges:
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    return graph


def exhaustive_clique_size(n, edges):
    return max(k for k in range(n + 1)
               for subset in combinations(range(n), k)
               if all(pair in edges for pair in combinations(subset, 2)))


def replaced(original, path, value):
    result = deepcopy(original)
    node = result
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = value
    return result


class DepthTests(unittest.TestCase):
    def assert_depth(self, rows, radius, supplied, expected, **limits):
        centre2, ids, replay = depth.maximum_depth(rows, radius, supplied, **limits)
        centre = tuple(Fraction(x, 2) for x in centre2)
        self.assertEqual(len(ids), expected)
        self.assertEqual(ids, covered(rows, centre, radius))
        self.assertEqual(replay["initial_depth"], len(covered(rows, supplied, radius)))
        self.assertEqual(replay["unsettled_boxes"], 0)
        self.assertLessEqual(replay["max_terminal_upper_bound"], expected)
        terminal = sum(replay[f"boxes_pruned_{stage}"]
                       for stage in ("on_generation", "on_pop", "after_midpoint"))
        self.assertEqual(replay["terminal_boxes"], terminal)
        self.assertEqual(terminal, replay["boxes_split"] + 1)
        self.assertEqual(replay["boxes_generated"], terminal + replay["boxes_split"])
        return centre, ids, replay

    def test_closed_tangency_repetitions_off_box_and_axis_permutations(self):
        a, b = (-7, -2, 5), (-1, 6, 5)
        rows = ((41, *a), (-2, *b), (17, *a), (3, *b), (29, *b))
        for axes in permutations(range(3)):
            with self.subTest(axes=axes):
                points = tuple(tuple(row[j + 1] for j in axes) for row in rows)
                permuted = tuple((row[0], *p) for row, p in zip(rows, points))
                supplied = tuple((50, -50, 60)[j] for j in axes)
                self.assertTrue(all(not min(col) - 5 <= x <= max(col) + 5
                                    for x, col in zip(supplied, zip(*points))))
                centre, ids, _ = self.assert_depth(permuted, 5, supplied, 5)
                self.assertEqual(centre, tuple((-4, 2, 5)[j] for j in axes))
                self.assertEqual(ids, (-2, 3, 17, 29, 41))
                # With open balls, the two distinct locations cannot be covered together.
                self.assertEqual(covered(permuted, centre, 5, lt), ())
                strict_edges = all_pair_edges(points, 100, lt)
                self.assertEqual(exhaustive_clique_size(5, strict_edges), 3)

                instance = clique.Instance(tuple(row[0] for row in rows), points, 1, 5, "tangent")
                report = clique.solve("tangent", instance)
                clique.verify("tangent", instance, report)
                self.assertEqual((report["clique_size"], report["edges"]), (5, 10))
                mean = (Fraction(-17, 5), Fraction(14, 5), 5)
                self.assertEqual(report["mean_translation"], [str(mean[j]) for j in axes])
                self.assertEqual(report["mean_count"], 3)

    def test_midpoint_witness_need_not_be_on_integer_grid(self):
        # Every integer centre has total squared distance >= 3 to the two
        # votes, so none can be within distance 1 of both.
        rows = ((10, 0, 0, 0), (-5, 1, 1, 1))
        centre, _, _ = self.assert_depth(rows, 1, (4, 4, 4), 2, max_boxes=1)
        self.assertEqual(centre, (Fraction(1, 2),) * 3)

    def test_box_keeps_closed_edge_and_corner_contacts(self):
        points = ((1, -3, -4, 3), (2, -3, -4, 5), (3, 9, 8, 4), (4, 9, 8, -1))
        box = (0, 0, 0), (6, 4, 4)
        # Clamping to the box gives squared distances 25, 26, 25, 26.
        self.assertEqual(depth.box_candidates(points, 25, *box), [points[0], points[2]])

    def test_exact_tetrahedron_separates_depth_clique_and_mean(self):
        votes = tuple(p for p in product((-1, 1), repeat=3) if p[0] * p[1] * p[2] == 1)
        rows = tuple((i, *p) for i, p in enumerate(votes))
        radius = Fraction(5, 3)
        origin = (0, 0, 0)

        # The mean is 0 and each vote has norm squared 3. Thus for every c,
        # sum_v |v-c|^2 = 4*(3+|c|^2) > 4*r^2: depth 4 is impossible.
        self.assertEqual(tuple(map(sum, zip(*votes))), origin)
        self.assertEqual({squared_distance(v, origin) for v in votes}, {3})
        self.assertLess(radius ** 2, 3)
        # Every face centroid has squared distance 8/3 to its three vertices.
        for face in combinations(votes, 3):
            centroid = tuple(Fraction(sum(axis), 3) for axis in zip(*face))
            self.assertEqual({squared_distance(v, centroid) for v in face}, {Fraction(8, 3)})
            self.assertEqual(len(covered(rows, centroid, radius)), 3)

        reg = depth.Registration(tuple((i, *map(Fraction, p)) for i, p in enumerate(votes)),
                                 radius, origin, (), "tetrahedron")
        _, scaled, r, supplied = depth.scale_registration(reg)
        self.assert_depth(scaled, r, supplied, 3, max_boxes=2001)
        self.assertEqual(covered(rows, origin, radius), ())

        # All pair distances squared are 8: the 2*r graph is K4, the r graph empty.
        self.assertEqual({squared_distance(p, q) for p, q in combinations(votes, 2)}, {8})
        good_edges = all_pair_edges(votes, (2 * radius) ** 2)
        wrong_edges = all_pair_edges(votes, radius ** 2)
        self.assertEqual(exhaustive_clique_size(4, good_edges), 4)
        self.assertEqual(exhaustive_clique_size(4, wrong_edges), 1)
        instance = clique.Instance(tuple(range(4)), tuple(tuple(3*x for x in p) for p in votes),
                                   3, 5, "tetrahedron")
        report = clique.solve("tetrahedron", instance)
        clique.verify("tetrahedron", instance, report)
        self.assertEqual(report["clique_size"], 4)
        self.assertEqual(report["edges"], 6)
        self.assertEqual(report["mean_translation"], ["0", "0", "0"])
        self.assertEqual(report["mean_count"], 0)

    def test_box_and_tree_limits_raise_until_proof_closes(self):
        rows = ((13, -5, -2, 7), (27, 0, -2, 7))
        supplied = (-5, -2, 7)
        for limits in ({"max_boxes": 1}, {"max_boxes": 2}, {"max_tree_depth": 0}):
            with self.subTest(limits=limits):
                with self.assertRaisesRegex(ArithmeticError, r"upper bound 2 > witnessed 1"):
                    depth.maximum_depth(rows, 1, supplied, **limits)
        centre, ids, replay = self.assert_depth(rows, 1, supplied, 1,
                                                max_boxes=3, max_tree_depth=1)
        self.assertEqual((centre, ids), (supplied, (13,)))
        self.assertEqual(replay["boxes_generated"], 3)
        self.assertEqual(replay["max_tree_depth"], 1)
        # The root x-interval [-6, 1] splits at -3, separating the candidates.
        trace = b"split 1 2 1\non_generation 2 1 1\non_generation 3 1 1\n"
        self.assertEqual(replay["trace_sha256"], hashlib.sha256(trace).hexdigest())

    def test_integer_grid_exhaustion_is_not_a_certificate(self):
        # At radius 1 this pair is disjoint, but [1, 2] meets both axial intervals.
        rows = ((1, 0, 0, 0), (2, 0, 0, 3))
        with self.assertRaisesRegex(ArithmeticError, "integer grid exhausted"):
            depth.maximum_depth(rows, 1, (0, 0, 0), max_boxes=2001)
        self.assert_depth(((1, 0, 0, 0), (2, 0, 0, 24)), 8, (0, 0, 0), 1,
                          max_boxes=2001)

    def test_all_tiny_collinear_multisets_against_interval_endpoints(self):
        # Projection onto the line only improves coverage. On a line an optimum
        # occurs at an endpoint of a covered interval (including radius zero).
        scale = 8
        offsets = (-scale, 0, scale)
        for n in range(1, 6):
            for xs in combinations_with_replacement((-4, -2, -1, 1, 3), n):
                coordinates = tuple(scale * x for x in xs)
                for r in (0, 2, 8, 10, 16, 18):
                    axis = (n + r // 2) % 3

                    def on_line(x):
                        return offsets[:axis] + (x,) + offsets[axis+1:]

                    endpoints = {x + sign*r for x in coordinates for sign in (-1, 1)}
                    best, q = max((sum(abs(x - q) <= r for x in coordinates), q)
                                  for q in endpoints)
                    rows = tuple((2*i - 7, *on_line(x)) for i, x in enumerate(coordinates))
                    # Integer nominal radii can have isolated optima. Supply
                    # the oracle witness to test upper-bound certification.
                    # Quarter-offset radii have no such contacts: start off box.
                    supplied = on_line(q) if r % scale == 0 else (64, 64, 64)
                    with self.subTest(xs=xs, radius=Fraction(r, scale)):
                        self.assert_depth(rows, r, supplied, best, max_boxes=2001)

    def test_bad_scaled_depth_input(self):
        valid = (((1, 0, 0, 0),), 1, (0, 0, 0))
        for args in (
            ((), 1, valid[2]),
            (((1, 0, 0, 0), (1, 1, 2, 3)), 1, valid[2]),
            (((True, 0, 0, 0),), 1, valid[2]),
            (((1, 0, 0),), 1, valid[2]),
            (((1, 0.0, 0, 0),), 1, valid[2]),
            (valid[0], -1, valid[2]),
            (valid[0], True, valid[2]),
            (valid[0], 1, (0, 0)),
            (valid[0], 1, (0, False, 0)),
        ):
            with self.subTest(args=args), self.assertRaises(ValueError):
                depth.maximum_depth(*args)
        for limits in ({"max_boxes": 0}, {"max_tree_depth": -1}):
            with self.subTest(limits=limits), self.assertRaises(ValueError):
                depth.maximum_depth(*valid, **limits)


class RegistrationTests(unittest.TestCase):
    # Non-orthogonal A, a nonzero source and false precomputed counts. Decimal
    # values on opposite sides of the threshold collapse together as floats.
    RAW = """{
      "sets": [{"id": "reference", "indices": [41, -2], "pose": [
        2, 0.5, 0, -0.05, 0, 1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 1
      ]}],
      "evidence": {"diagnosticTolerance": 0.10000000000000000001},
      "clique": [41, 17], "edges": 999,
      "proposals": [
        {"id": 41, "source": [0.2, -0.4, 0.3], "target": [0.04999999999999999999, -0.7, 0.5]},
        {"id": -2, "source": [0.2, -0.4, 0.3], "target": [0.25000000000000000001, -0.7, 0.5]},
        {"id": 17, "source": [0.2, -0.4, 0.3], "target": [0.25000000000000000002, -0.7, 0.5]}
      ]
    }
    """

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "case.json"

    def test_exact_rational_nominal_tolerance_and_fixed_pose(self):
        self.path.write_text(self.RAW, encoding="utf-8")
        eps = Fraction(1, 10**20)
        radius = Fraction(1, 10) + eps
        supplied = (Fraction(-1, 20), 0, 0)
        votes = ((41, supplied[0] - radius, 0, 0),
                 (-2, supplied[0] + radius, 0, 0),
                 (17, supplied[0] + radius + eps, 0, 0))
        data_hash = hashlib.sha256(self.RAW.encode("utf-8")).hexdigest()

        registration = depth.load_registration(self.path)
        self.assertEqual(registration, depth.Registration(votes, radius, supplied,
                                                          (-2, 41), data_hash))
        scale, points, r, t = depth.scale_registration(registration, extra_bits=3)
        self.assertEqual(scale, 8 * 10**20)
        self.assertEqual(points, tuple((label, *(scale*x for x in p)) for label, *p in votes))
        self.assertEqual((r, t), (scale * radius, tuple(scale*x for x in supplied)))
        self.assertTrue(all(type(x) is int for row in points for x in row))
        self.assertTrue(all(type(x) is int for x in (r, *t)))
        for bits in (-1, True, 0.5):
            with self.subTest(extra_bits=bits), self.assertRaises(ValueError):
                depth.scale_registration(registration, extra_bits=bits)

        result = depth.solve(self.path, max_boxes=2001)
        self.assertEqual(result["data_sha256"], data_hash)
        self.assertEqual(result["radius"], str(radius))
        self.assertEqual(result["supplied_count"], 2)
        self.assertTrue(result["reference_ids_match"])
        self.assertEqual(result["supplied_covered_ids"], (-2, 41))
        self.assertEqual(result["maximum_depth"], 2)
        witness = tuple(map(Fraction, result["witness_translation"]))
        self.assertEqual(result["witness_covered_ids"], covered(votes, witness, radius))
        self.assertEqual(len(result["witness_covered_ids"]), 2)

        instance = clique.load_instance(self.path)
        self.assertEqual(instance.ids, (-2, 17, 41))
        self.assertEqual(instance.scale, 10**20)
        self.assertEqual(Fraction(instance.radius, instance.scale), radius)
        self.assertEqual(instance.sha256, data_hash)
        by_id = {label: tuple(p) for label, *p in votes}
        self.assertEqual(tuple(tuple(Fraction(x, instance.scale) for x in p)
                               for p in instance.points), tuple(by_id[i] for i in instance.ids))
        graph = bit_graph(3, {(0, 1), (0, 2)})
        for builder in (clique.grid_pairs, clique.sweep_pairs):
            self.assertEqual(clique.adjacency(instance, builder), graph)
        report = clique.solve("decimal", instance)
        clique.verify("decimal", instance, json.loads(json.dumps(report)))
        self.assertEqual((report["clique_size"], report["edges"]), (2, 2))
        self.assertEqual(report["mean_count"], 2)

    def test_reference_indices_are_a_depth_claim_not_a_clique_hint(self):
        self.path.write_text(self.RAW.replace("[41, -2]", "[41, 17]"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, r"unexpected=\[-2\], missing=\[17\]"):
            depth.solve(self.path)
        instance = clique.load_instance(self.path)
        self.assertEqual(clique.solve("decimal", instance)["clique_size"], 2)

    def test_malformed_registration(self):
        base = json.loads(self.RAW)
        for path, value in (
            (("sets",), []),
            (("sets",), base["sets"] * 2),
            (("sets", 0, "pose"), base["sets"][0]["pose"][:-1]),
            (("sets", 0, "pose", 1), "0.5"),
            (("evidence", "diagnosticTolerance"), -1),
            (("evidence", "diagnosticTolerance"), True),
            (("evidence", "diagnosticTolerance"), "0.1"),
            (("evidence", "diagnosticTolerance"), float("nan")),
            (("evidence", "diagnosticTolerance"), float("inf")),
            (("proposals",), []),
            (("proposals", 0, "id"), -2),
            (("proposals", 0, "id"), True),
            (("proposals", 0, "source"), [1, 2]),
            (("proposals", 0, "target"), [1, 2, 3, 4]),
            (("proposals", 0, "target", 2), "0.5"),
        ):
            self.path.write_text(json.dumps(replaced(base, path, value)), encoding="utf-8")
            for loader in (depth.load_registration, clique.load_instance):
                with self.subTest(loader=loader.__name__, path=path, value=value):
                    with self.assertRaises(ValueError):
                        loader(self.path)
        for indices in ([41, 41], [99], [True], "41"):
            self.path.write_text(json.dumps(replaced(base, ("sets", 0, "indices"), indices)),
                                 encoding="utf-8")
            with self.subTest(indices=indices), self.assertRaises(ValueError):
                depth.load_registration(self.path)
        self.path.write_text('{"sets": [], "sets": []}', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            depth.load_registration(self.path)


class CliqueTests(unittest.TestCase):
    def assert_search_matches_subsets(self, n, edges):
        graph = bit_graph(n, edges)
        labels = tuple((-1)**i * (11*i + 3) for i in range(n))
        ids, evidence = clique.maximum_clique(graph, labels)
        expected = exhaustive_clique_size(n, edges)
        self.assertEqual(len(ids), expected)
        self.assertEqual(ids, sorted(set(ids)))
        positions = sorted(labels.index(label) for label in ids)
        self.assertTrue(all(pair in edges for pair in combinations(positions, 2)))
        self.assertEqual(evidence["bound"], expected)
        clique.verify_upper_bound(graph, labels, expected, evidence)

    def test_every_simple_graph_up_to_five_vertices(self):
        for n in range(6):
            pairs = tuple(combinations(range(n), 2))
            for mask in range(1 << len(pairs)):
                edges = {edge for i, edge in enumerate(pairs) if mask & (1 << i)}
                with self.subTest(n=n, edge_mask=mask):
                    self.assert_search_matches_subsets(n, edges)

    def test_seeded_larger_graphs(self):
        rng = random.Random(76031)
        for n in range(6, 12):
            for density in (15, 40, 65, 90):
                for trial in range(4):
                    edges = {pair for pair in combinations(range(n), 2)
                             if rng.randrange(100) < density}
                    with self.subTest(n=n, density=density, trial=trial):
                        self.assert_search_matches_subsets(n, edges)

    def test_both_graph_builders_against_exact_all_pairs(self):
        boundary = ((-6, -6, -6), (0, -6, -6), (-6, 0, -6), (-6, -6, 0),
                    (0, 0, 0), (-1, -1, -1), (-5, -5, -5), (-6, -6, -6),
                    (1, -6, -6), (-7, -6, -6), (6, 0, 0), (0, 6, 0), (6, 6, 0))
        shift = (2**61, -2**64, 2**65)
        cases = [(3, boundary), (3, tuple(tuple(a+b for a, b in zip(p, shift))
                                         for p in boundary))]
        rng = random.Random(42013)
        for _ in range(40):
            r = rng.randrange(1, 7)
            points = tuple(tuple(rng.randrange(-6*r, 6*r+1) for _ in range(3))
                           for _ in range(rng.randrange(2, 25)))
            cases.append((r, points + (points[0],)))
        for index, (r, points) in enumerate(cases):
            instance = clique.Instance(tuple(range(len(points))), points, 1, r, "all-pairs")
            graph = bit_graph(len(points), all_pair_edges(points, (2*r)**2))
            for builder in (clique.grid_pairs, clique.sweep_pairs):
                with self.subTest(case=index, builder=builder.__name__):
                    self.assertEqual(clique.adjacency(instance, builder), graph)

    def test_corrupted_clique_reports(self):
        # C5 in cyclic order a,d,c,b,e,a. Branching on d leaves its two
        # independent neighbors in the child and a 2-colorable path at the root.
        a, b, c, d, e = labels = (-40, -7, 11, 45, 92)
        points = ((0, 5, 0), (-3, -4, 0), (3, -4, 0), (5, 2, 0), (-5, 2, 0))
        instance = clique.Instance(labels, points, 1, 4, "cycle")
        report = clique.solve("cycle", instance)
        self.assertEqual((report["clique_size"], report["edges"]), (2, 5))
        clique.verify("cycle", instance, report)
        # Use a handcrafted valid proof so the mutations don't depend on the
        # search heuristic's tie breaking or choice of proof structure.
        ev = ("upper_bound_evidence",)
        proof = ev + ("proof",)
        branch = proof + ("branches",)
        colors = proof + ("colors",)
        report = replaced(report, ev, {
            "bound": 2, "core_degree": 2, "core_ids": list(labels),
            "proof": {"branches": [[d, {"branches": [], "colors": [[a, c]]}]],
                      "colors": [[a, b], [c, e]]},
        })
        clique.verify("cycle", instance, report)
        for path, value, message in (
            (("edges",), 4, "metadata mismatch"),
            (("ids",), [a, b], "clique witness contains a nonedge"),
            (("ids",), [a, a], "invalid clique witness labels"),
            (("ids",), [a, 999], "invalid clique witness labels"),
            (("mean_count",), report["mean_count"] + 1, "witness mismatch"),
            (ev + ("bound",), 3, "upper bound differs from witness"),
            (ev + ("core_degree",), 3, "invalid core degree"),
            (ev + ("core_ids",), [*labels, 999], "unknown label in proof"),
            (ev + ("core_ids",), [*labels, a], "duplicate core id"),
            (ev + ("core_ids",), list(labels[:-1]), "could not peel"),
            (proof, None, "invalid cardinality leaf"),
            (branch + (0, 0), 999, "unknown label in proof"),
            (branch + (0, 1), None, "invalid cardinality leaf"),
            (branch + (0, 1, "branches"), [[b, None]], "invalid branch vertex"),
            (branch, [], "coloring does not prove the claimed bound"),
            (colors + (0,), [a, e], "color class contains an edge"),
            (colors + (0,), [a, a], "repeated or unavailable vertex"),
            (colors + (0,), [a], "invalid nonsingleton color class"),
            (colors + (0, 0), 999, "unknown label in proof"),
        ):
            with self.subTest(path=path, value=value), self.assertRaisesRegex(ValueError, message):
                clique.verify("cycle", instance, replaced(report, path, value))
        # Keep a valid witness and self-consistent statistics for a false claim
        # of optimality at size 1. Its purported upper bound must still fail.
        mean, count = clique.clique_statistics(instance, [a])
        report.update(ids=[a], clique_size=1, mean_translation=mean, mean_count=count)
        report[ev[0]].update(bound=1, core_degree=1, proof=None)
        with self.assertRaisesRegex(ValueError, "invalid cardinality leaf"):
            clique.verify("cycle", instance, report)


if __name__ == "__main__":
    unittest.main()
