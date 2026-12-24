# Translation consensus on seven point-cloud examples

How close is pairwise agreement to agreement on one translation? In all
seven examples, the largest clique has between one and seven more proposals
than can be satisfied together. We also checked every way to choose a
maximum clique. Of the 42 labelled choices, just one gives an optimal
translation by taking the mean. With an exact refit giving priority
to the chosen clique, 27 choices attain the joint optimum and 15 fall
short of it.

These are checks of the objective in the paper's registration table.
The programs below use exact rational subdivision and graph search. They
give no timings for the cutting algorithm and measure no error relative
to a ground-truth alignment.

[Nearest translations](nearest/README.md) asks how far the supplied
translation must move for each count. The [timing logs](timings/PROVENANCE.md)
compare local and global box searches.

## Reproduce the table

Run from this directory. The programs use the Python standard library
(tested with CPython 3.14.10). Keep the eight JSON inputs in a dedicated
directory outside the project. Set `INPUT_DIR` to that directory. With
the files already present the replay is offline:

```sh
python3 -B replay.py "$INPUT_DIR"
```

For the first run, `python3 -B replay.py --fetch "$INPUT_DIR"` downloads
missing exports from the public supplement, checks their SHA-256 digests
against [inputs.sha256](inputs.sha256) and performs the same replay.
It refuses to replace a file whose contents have changed. The network
address is a live site. The pins specify which version produced these
results.

The replay writes eight fresh reports in a temporary directory, using the
fresh outputs as inputs to the later checks. It compares every byte with
the corresponding file in [results/](results/), checks script, input and
report bindings, recomputes the histograms, and prints the table. Expected
last line:

```text
Totals: 42 maximum cliques; mean-optimal hits 1/42; refit losses 15/42; 21,606 proposals
```

Additional checks:

```sh
python3 -B -m unittest -q
python3 -O -B -m unittest -q
python3 -B ../../audit/check_registration_margins.py --self-test
python3 -B ../../audit/check_registration_margins.py "$INPUT_DIR"
```

The margins audit checks the joint optimum at the expanded radius, the
clique certificate, the graph and the mean of one selected maximum clique
per case. A separate table audit, `audit/check_registration_table.py`,
stays with the manuscript because it reads the LaTeX source. It checks
both the LaTeX and Markdown rows, the
scan names and indices in the manifest, and the totals in the text.
It rescores every witness without importing the search programs. For
the upper bounds and the completeness of the clique lists, it checks
the recorded results and file hashes. Run the full replay to repeat the
searches for all the means and refits. The optional
`--check-upstream` flag on the table audit compares the pinned files with
the online exports and the corresponding Git LFS pointers.

## Inputs and interpretation

The source is the [public supplement](https://ariarobotics.github.io/mc-vs-mc-registration/)
to Babanazari and Fathian, [arXiv:2610.27275v2](https://arxiv.org/abs/2610.27275v2).
We used every entry in the [real-world manifest](https://ariarobotics.github.io/mc-vs-mc-registration/data/real-world/manifest.json).
For each `id`, save the adjacent `id/study.json` as `id.json`. The
exports matched [revision 3dd8db07](https://github.com/ariarobotics/mc-vs-mc-registration/tree/3dd8db07a476f03d8479d919c11b12e74a783adc/website/public/data/real-world)
on 22 December 2026. We checked the public bytes against the SHA-256
and byte count in each of the eight Git LFS pointers.
The repository specifies PolyForm Noncommercial 1.0.0. Rights to
redistribute the underlying scans have not been established here.
No raw exports are included.

| Export | Pair | Proposals | Tolerance (m) | Reference | Mean | Refit | Joint | Clique | Losses |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `studyroom` | 3DMatch Studyroom 45-46 | 1298 | 0.05 | 139 | 153 | 157 | 157 | 160 | 0/2 |
| `hotel` | 3DMatch Hotel 12-17 | 888 | 0.05 | 27 | 32-34 | 36 | 36 | 38 | 0/4 |
| `loop-closure` | KITTI-LC 06, scans 50-859 | 5604 | 0.30 | 42 | 52-53 | 53 | 53 | 56 | 0/3 |
| `gazebo` | ETH Gazebo winter 21-24 | 5039 | 0.10 | 193 | 195-198 | 202-203 | 203 | 210 | 9/16 |
| `forest` | ETH Forest summer 30-32 | 5413 | 0.10 | 101 | 102-106 | 106-108 | 108 | 110 | 3/12 |
| `low-overlap` | 3DLoMatch Lab 2-6 | 925 | 0.05 | 13 | 18-20 | 21-22 | 22 | 23 | 3/4 |
| `resso` | RESSO 0-12 | 2439 | 0.05 | 31 | 32 | 36 | 36 | 39 | 0/1 |

We treat each decimal as an exact rational. Each `proposals` row has its
own label and a source and target point \(p_i,q_i\). Take the upper left
\(3\times3\) block \(A\) and the first three entries \(t_0\) of the fourth
column of the row-major `pose` matrix in the `sets` entry with `id` equal
to `reference`. The votes are \(v_i=q_i-Ap_i\).
The tolerance \(r\) is `evidence.diagnosticTolerance`, equal here to
`voxelSize` and half of `epsilon`. See the viewer's [units](https://github.com/ariarobotics/mc-vs-mc-registration/blob/3dd8db07a476f03d8479d919c11b12e74a783adc/website/src/components/RealWorldExplorer.astro#L47),
[pose handling](https://github.com/ariarobotics/mc-vs-mc-registration/blob/3dd8db07a476f03d8479d919c11b12e74a783adc/website/src/lib/real-world-viewer.ts#L214-L236)
and [residual test](https://github.com/ariarobotics/mc-vs-mc-registration/blob/3dd8db07a476f03d8479d919c11b12e74a783adc/website/src/lib/real-world-viewer.ts#L592-L612).

- **Reference** counts \(S(t_0)\), where \(S(t)=\{i:\|v_i-t\|\le r\}\).
  The resulting labels reproduce the supplied reference labels exactly.
- **Joint** maximizes \(|S(t)|\) over all real translations.
- **Clique** maximizes the number of labels with all pair distances at
  most \(2r\). This graph depends on \(A\). Section 8 of the cited paper
  instead studies rigid motions with a rotation-invariant test based on
  differences of interpoint distances. The seven website exports include
  RESSO in addition to the five benchmark datasets in that study.
- **Mean** and **Refit** give the minimum and maximum total coverage over
  the labelled maximum cliques \(C\). Mean takes the average vote in
  \(C\). Refit maximizes \((N+1)|S(t)\cap C|+|S(t)|\), assigning weight
  \(N+2\) inside \(C\) and 1 elsewhere. This first maximizes hits
  inside \(C\), then total hits. **Losses** counts cliques whose refit
  falls short of Joint, divided by the number of maximum cliques.

Both totals include hits outside the chosen clique. This occurs for 25
means and 26 refits. The refit improves its own mean's total 41 times
and ties once. Only the lexicographic improvement is guaranteed in
general. Every case has a clique whose refit reaches Joint.

## What the searches establish

| Programs and reports | Check |
| --- | --- |
| [depth.py](depth.py), [clique.py](clique.py) | Find a witness for joint depth, one maximum clique, and an upper bound for each problem. |
| [verify.py](verify.py) | Parse the exports separately, rescore the witnesses, repeat the depth bound by exact subdivision and check the clique certificate. |
| [robustness.py](robustness.py) | Compare the graphs at two thresholds, the supplied hits, the selected mean, and a contracted witness with the expanded upper bound. |
| [means.py](means.py), [check_means.py](check_means.py) | Enumerate all maximum cliques, rescore every mean and check stability. The second enumeration uses degree pruning and include/exclude branches without colouring. |
| [refit.py](refit.py), [check_refit.py](check_refit.py) | Solve all 42 weighted problems and repeat the upper bounds by an independent depth-first search. The checker uses the mean report for the clique list; completeness is checked in the preceding stage. |

Clamping a translation to the coordinate ranges of the votes cannot
increase any distance. For a closed box, the sum of weights of the balls
meeting the box bounds the score at every point in it. The two closed
children of a split cover the parent, including the splitting plane.
The reported bound is valid when every terminal box is bounded by the
witness. Search limits cause an error. Rational subdivision need not
find every isolated optimum in other inputs. The depth report records
the witness and summary statistics; verification reruns the bound.

The clique bound uses degree deletions, proper colourings and branching.
Enumeration has to retain ties. With \(k>0\) vertices still needed, it
can delete vertices of degree below \(k-1\) and prune a branch covered
by fewer than \(k\) colours. The include branch retains the selected
vertex's neighbours and the exclude branch removes that vertex alone.

Every reported count survives independent vote displacements of at
most \(\delta=10^{-8}\) metres. Identical graphs at \(2(r\pm\delta)\)
fix the whole maximum-clique family. Contracted witnesses at
\(r-\delta\) match upper bounds at \(r+\delta\), also for each weighted
refit. Endpoint checks use \(r\pm\delta\) for the fixed translation and
\(r\pm2\delta\) for the recomputed means. The extra \(\delta\) allows
the mean to move too. No claim concerns the stability of every
maximizing translation.

The exported matrices have positive determinants and nonzero Frobenius
defects \(\|A^{\mathsf T}A-I\|_F<10^{-13}\). All source norms are below
100 metres. Passing to the polar rotation moves each vote by less than
\(10^{-11}\) metres, within the checked margin. The [Lean library](../../formal/README.md)
proves the mathematical implications of these hypotheses and of the
certificate rules. Parsing, search, data values and replay are Python
checks. They are separate from the machine proofs of the asymptotic bounds.
