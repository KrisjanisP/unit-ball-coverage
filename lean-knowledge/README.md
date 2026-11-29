# LUMII reusable formalized results

A source library of reusable lemmas and theorems, not a collection of
disconnected snippets. Application projects import it as the local Lake
package `lumiiKnowledge`. There is one authoritative proof source per result.

## Current catalogue

**58 results passed compilation and transitive dependency auditing on
2026-11-29**, with Lean `4.36.0-rc2` and mathlib revision
`4dcd48f9a8a6bc61472af7148f179a36c4b47c75`. The current
`verification.json` binds these results to source/configuration hashes.
All use at most `propext`, `Classical.choice`, and `Quot.sound` beyond
Lean's kernel. Checked status applies to their exact statements, not to
the full maximum-coverage algorithm or its running time.

Machine-searchable entries: [catalogue.json](catalogue.json).
Plain-language mathematical guide: [CATALOGUE.md](CATALOGUE.md).

| Module | Purpose | Results |
| --- | --- | --- |
| `Lumii.CompactExpansion` | Compact-domain threshold expansion and index certificates | 4 |
| `Lumii.CoverageThresholds` | Indexed coverage counts and attainable thresholds | 3 |
| `Lumii.LimitCoverage` | Optimality and exact label recovery at a limiting centre | 3 |
| `Lumii.AnchorCoverage` | A tight optimal centre, exact cap membership, and correctness of selecting the best anchor given cap maximizers | 5 |
| `Lumii.StereographicCaps` | Inverse chart identities and closed disk, exterior and linear cap tests | 9 |
| `Lumii.CapFrame` | The selected pole misses all regular cap boundaries | 1 |
| `Lumii.CapClassification` | Full, regular and singleton cap membership on a unit sphere | 2 |
| `Lumii.SphereDepth` | Rescoring the pole, tips and planar witness; inverse frame and original labels | 3 |
| `Lumii.SpatialCoverage` | Planar solver contract, optimal sphere point and 3D unit-ball placement | 3 |
| `Lumii.CircleGrouping` | Coincident supports and the 3D result from weighted planar depth | 4 |
| `Lumii.PlanarContacts` | Constructing a rim mark and all contacts of distinct circles | 3 |
| `Lumii.PlanarFrontier` | Moving a feasible point to a mark or a pair contact without losing closed sides | 1 |
| `Lumii.PlanarCandidates` | Finite candidate scan, real weights and an unconditional 3D placement specification | 6 |
| `Lumii.SplitSchedule` | Pending-component accounting and a conditional 47-seed bound | 2 |
| `Lumii.TraversalCounts` | Witness counts and total length of traversal words | 9 |

## Reproduce or import

The proof text is the `.lean` files in this directory
and its `Lumii/` subdirectory, not the `.lake/` tree. `.lake/` holds compiled output and, in
an importing project, the mathlib dependency checkout; it is gitignored and
regenerable. A receipt's `source_sha256` covers the `.lean` sources and
configuration, not cache bytes.

From this directory, use the companion's research workspace and committed
manifest. On a clean checkout, fetching the pinned dependencies and mathlib
cache requires network access and the pinned Lean toolchain:

```sh
cd ../research/max-cover-sphere/formal
lake exe cache get
python3 -B check.py
```

Do not run `lake update` when reproducing the bundled manifest: it can
change resolved dependency revisions. The checker builds the project and
shared library, then writes `verification.json` in both directories,
including the absolute path of the workspace. To preserve the shipped receipts,
run it in a disposable copy; do not publish a locally generated receipt without
reviewing its paths. The shipped receipts normalize only the informational
`project` field to `research/max-cover-sphere/formal`, relative to the archive
root; the checker itself records an absolute path. Offline reproduction
requires the pinned toolchain and all matching dependency sources and build
caches to be available already.

An importing `lakefile.toml` uses a path relative to itself:

```toml
[[require]]
name = "lumiiKnowledge"
path = "../../../lean-knowledge"
```

Then import the module by name, or `import Lumii` for the whole library.
The old `MaxCover` namespace remains
available through the research project's compatibility module.

## Addition checklist

1. Search this catalogue and mathlib before adding another version.
2. State the most useful honest generalization, including edge cases.
3. Keep exploratory or incomplete files in the research project's notes,
   outside this library. Never substitute a custom assumption for a proof.
4. Add a catalogue entry and an explicit `#print axioms` line in `Audit.lean`.
5. Compile, audit, and inspect the actual statement. Update the guide with
   what is and is not established. A stale receipt is not current evidence.
6. Import from application projects rather than copying the proof.

The audit is fail-closed on missing tools, changed pins, unfinished proof
markers, missing theorem-audit output, and unexpected foundational assumptions.
It records the project workspace used for checking. It is a reproducibility
aid, not an independent cryptographic attestation of execution.
