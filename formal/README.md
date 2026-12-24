# Lean proofs for maximum coverage

A Lean 4 project with two libraries. `Lumii` contains the proofs.
`MaxCover` contains worked examples. The audit of 24 December 2026 covers
2,145 catalogued results and 177 examples in 813 modules. They use only
the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

Throughout, $D\ge2$ is fixed, balls are closed and points may repeat or
lie in a lower-dimensional subspace. No general position is assumed.

| Result | Lean | What is proved |
| --- | --- | --- |
| A unit ball covering the most of $N$ points, in $O(N^D)$ time and $O(N)$ space. Also for nonnegative weights, and for balls and closed exteriors of any radii. | [`Driver.Build.rom_runs`](Lumii/Driver/Build/Ordered.lean) | Correct answer, time and storage of a program on the array machine |
| A deepest point for $m$ circle rows with $k$ distinct circles, in $O(m\log m+k^2)$ time and $O(m)$ space | [`Flat.grouped`](Lumii/Driver/FlatPlacement.lean) | The same |
| Unit balls in $O(N\log N+Q)$ time, where $Q$ counts the $D$-subsets that fit in a unit ball | [`Localize.rom_runs`](Lumii/Localize/ROM.lean) | The same |
| A largest matching of two separated clouds of $n$ points in $\mathbb R^3$ under translation, in $O(n^4)$ time and $O(n)$ space | [`Consensus.raw_unpaired_machine`](Lumii/Driver/NormalizeMatching.lean) | The same on the four-stack machine |
| The same matching in $O(n^2\log n+Q)$ time | [`Flow.raw_streaming_search`](Lumii/Localize/RawStreaming.lean) | Correct answer. The local searches are programs; the steps between them are counted structurally. |
| A nearest centre to a given point for every number of covered points | [`Profile.quota_exact`](Lumii/Localize/QuotaExact.lean), [`sparse_exact`, `sparse_cost`](Lumii/Localize/QuotaSparse.lean), [`pair_exact`](Lumii/Localize/QuotaPairs.lean) | Correct answer and the number of candidates. No program. |
| Tight bounds on the number of fixed affine scores that represent or approximate the optimum | [`minimum_forms`](Lumii/ScoreBound/Minimum.lean), [`critical_minima`](Lumii/ScoreBound/CriticalMinima.lean) | Combinatorial bounds |
| Finding a hyperplane through the most integer points, reduced to unit-ball placement on twice as many points | [`Lens.incidence_spec`](Lumii/Lens/Encoding.lean), [`Driver.incidence_machine`](Lumii/Driver/Incidence.lean) | The reduction, and a program that calls a supplied solver |
| The rules behind the registration checks: few tight balls determine a nearest point, box bounds, small perturbations | [`exists_near_support`](Lumii/Localize/NearSupport.lean), [`ProfileCert.exact`](Lumii/Localize/NearBoxes.lean), [`quota_sandwich`](Lumii/Localize/NearPerturb.lean) | Geometry. The data checks run outside Lean. |

[catalogue.json](catalogue.json) lists every audited result with a
one-line summary. [CATALOGUE.md](CATALOGUE.md) explains the early ones in
words.

## What a reader has to check

Lean checks the proofs. Whether the statements mean what we say is for a
reader to judge. For the main theorem, these definitions matter:

| Definition | Meaning |
| --- | --- |
| [`covered`, `weight`](Lumii/Driver/Unit.lean) | The labels within distance one of a point, and their total weight |
| [`hits`](Lumii/Driver/Labels.lean) | The same for individual radii and sides |
| [`start`, `finish`](Lumii/Driver/Interface.lean) | Where the program finds its input and leaves its output |
| [`Flat.Instr`, `Flat.Step`](Lumii/Driver/Flat.lean) | The instructions and what one step does |
| [`Flat.Runs`](Lumii/Driver/FlatRun.lean) | Reaching the output within $t$ steps, using an array of $4b$ words and a fixed number of registers |
| [`RunsOn`](Lumii/Driver/Run.lean) | The same for the simpler machine with four stacks and $b$ live words in total |

In Lean the dimension is `d + 2`. The constant depends on `d` only: it is
chosen before the number of points and their positions. A program for the
four-stack machine is compiled to the array machine with at most 23 times
as many steps.

The machine works with exact real numbers, including square roots, and
counts words. The read-only program is not part of the storage bound. The
theorems say nothing about bit lengths or rounding. The generated programs
exist to prove the bounds and are far too large to run:
[one routine alone](Lumii/PlaneCut/Ram/Unroll/Scale.lean) exceeds
$2^{76}$ instructions. The Python and C++ programs in this project are
separate and not verified in Lean.

## Reproduce

Install [elan](https://github.com/leanprover/elan). Then, in this directory:

```sh
lake exe cache get
python3 -B check.py
```

The first command downloads compiled mathlib files for the pinned
revision. The second builds both libraries, rejects `sorry`, new axioms and
`native_decide`, prints the axioms behind every catalogued result, and
writes [verification.json](verification.json) with the hashes of all
sources. This took 26 minutes with three threads. A plain `lake build`
checks the proofs but not the axioms.

Lean is pinned to `v4.36.0-rc2` and mathlib to
`4dcd48f9a8a6bc61472af7148f179a36c4b47c75`.

## Adding a result

Search the catalogue and mathlib first. Put the proof in `Lumii/`, import
it in `Lumii.lean`, add an entry to `catalogue.json` and a
`#print axioms` line to `Audit.lean`, and run `check.py`. Unfinished files
go in `drafts/`, which checked files cannot import.
