# Unit-ball coverage: proof and code artifact

Companion to *Placing a unit ball to cover the most points in fixed dimension*.

- **Proofs.** The [finite planar solver](lean-knowledge/Lumii/PlanarCandidates.lean) scores the origin, one mark per circle, and all pair contacts. It maximizes depth even for arbitrary nonnegative real inside and outside weights. With this solver the 3D placement theorem returns an optimal centre, count and covered indices with no outside solver hypothesis. The [58-result catalogue](lean-knowledge/CATALOGUE.md) distinguishes this direct scan from the paper's faster `PlaneDepth` cutting algorithm, whose resource bounds are not Lean-checked.
- **Worked examples.** The [concrete solver checks](research/max-cover-sphere/formal/MaxCover/PlanarSpec.lean) recover the unique planar contact `(2,1)` and, in the paper's three-site walk, centre `(0,0,1)`, count three and all three labels.
- **Code.** The [3D reference solver](research/max-cover-sphere/src/spatial_unit_coverage.py) returns a centre, count and covered indices on rational inputs. The [code companion](research/max-cover-sphere/audit/REPRODUCIBILITY.md) explains what the eight finite checks compare, including how the independent oracles handle tangencies. These tests do not measure the theorem's worst-case bounds.
- **Citation.** No software DOI has been minted. For now, identify the exact source by its Git commit. When a version is archived, cite that version's DOI in the paper.

## Reproduce

Clone the private repository with access enabled:

```sh
git clone https://github.com/KrisjanisP/unit-ball-coverage.git
cd unit-ball-coverage
python3 -B run_geometry_audits.py
```

The eight checks need only Python 3's standard library.

For Lean, install elan and the pinned toolchain; network access is needed to fetch pinned Lake dependencies and the mathlib cache on a clean clone:

```sh
cd research/max-cover-sphere/formal
lake exe cache get
python3 -B check.py
```

Use the committed Lake manifest for the pinned dependency revisions. `check.py` builds the project and audits the transitive axioms for all 58 catalogued results. It writes [a receipt](research/max-cover-sphere/formal/verification.json) bound to the proof sources and configuration. See the [audited declarations](lean-knowledge/Audit.lean), [anchor statements](research/max-cover-sphere/formal/MaxCover/AnchorSpec.lean) and [sphere-to-ball examples](research/max-cover-sphere/formal/MaxCover/SphereSpec.lean).

## Maintainer export

Edit the original project or shared proof library first. In the original workspace layout, run `python3 -B export_sources.py` here to refresh the paths in [EXPORT_FILES.txt](EXPORT_FILES.txt), then rerun the audits. Add new dependencies explicitly and review the diff and regenerated receipts before committing. The top-level runner and checkout-specific documentation are maintained here.
