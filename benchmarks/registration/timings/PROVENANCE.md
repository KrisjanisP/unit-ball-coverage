# Box solver measurements, 2026-12-22

## Five ways to select inputs

`paired-2026-12-22.jsonl` is an exact copy of
`/tmp/opencode-runtime/opencode/sphere-alg26/check/sparse/paired-2026-12-22.jsonl`.
Its SHA-256, input pins and producer source hashes were verified. The header
records CPython 3.14.10, CPU 6 affinity, five timed rounds, a separate
counts-only round, 120 s worker timeout, and worker hash seed 0. No original
launch transcript was supplied.

From `/workspace/lumii/research/max-cover-sphere`, the following exited 0
and verified 210 trials. The text file is unmodified stdout.

```sh
taskset -c 4 python3 -B audit/check_paired.py /tmp/opencode-runtime/opencode/sphere-alg26/registration-inputs benchmarks/registration/timings/paired-2026-12-22.jsonl > benchmarks/registration/timings/audit-2026-12-22.txt
```

Audit interpreter: CPython 3.14.10 (`main, Oct 25 2026, 17:12:00`,
GCC 15.3.0). Audit source hashes at capture (paths relative to project root):

```text
f97ab46bbbc1ee2eca62c98aeb3bdf29e8bd55d0e642204b632f429a1a04ac17  audit/check_paired.py
5fe3b5ad414eff7093f25e4cc33fb820957bfe10e8b5ce0e8f4461201462980c  audit/check_localization.py
14f417e0d08c481c31bd8053140577d940515a45c78817d6f1f8ebf9681fc037  benchmarks/registration/verify.py
```

The audit also reads the existing `benchmarks/registration/results/{depth,verify,clique}.json`
in place; it does not rerun the timed workers. The timing observations are
host-specific. Pinned input exports, scans, existing results, project source,
and runtime files are not recopied. The JSONL retains derived witness centres,
coverage labels and host hardware/runtime metadata.

## Sharing the pruning threshold

The second experiment kept the 64 local inputs of `large` fixed. `restart`
solved each one independently. `share` carried the best count from earlier
inputs into the pruning test. Both variants stored an actual witness for any
improvement. `whole` ran the same integer loop once on each full input.
The [audit](threshold-audit-2026-12-22.txt) compares the deterministic
`whole` and `restart` results with their counterparts in the first experiment.
Use times from within each experiment for comparisons.

The [untimed control](threshold-smoke-2026-12-22.jsonl) is a byte copy of
`smoke-all-untimed.jsonl` in the scratch directory below. It contains one
round of 21 trials. The [timed log](threshold-2026-12-22.jsonl) records six
rotated rounds (126 trials). All processes completed within the individual
120 s limits. The recorded processor is an Intel Xeon Gold 6442Y, logical
CPU 6, running Linux and CPython 3.14.10. Launch from `benchmarks/registration/`:

```sh
scratch=/tmp/opencode-runtime/opencode/sphere-alg26
taskset -c 6 python3 -B threshold.py "$scratch/registration-inputs" --rounds 6 --timeout 120 --output "$scratch/threshold/threshold-2026-12-22.jsonl"
```

For a replay choose a fresh output path and a CPU available to the process.
The audit commands below run from the project root using the same input
directory. The two `*-audit-*.txt` files contain the corresponding stdout.

```sh
python3 -B audit/check_threshold.py "$scratch/registration-inputs" benchmarks/registration/timings/threshold-smoke-2026-12-22.jsonl
python3 -B audit/check_threshold.py "$scratch/registration-inputs" benchmarks/registration/timings/threshold-2026-12-22.jsonl
```

SHA-256 of the additional sources at capture:

```text
5b8bf30ef2f7bbd08644a8edcd4bc5545d641714d40c1aa4405d8ddbd6a8c21e  benchmarks/registration/threshold.py
e722bc6a1c16f8c94a5bd92af70a34b0c4a2989b7b889cbb4608369e910a3fbb  benchmarks/registration/test_threshold.py
61e2d159a3d3e0ab5948e9447beb01b989b664ea86ac111a5f5e7709ba829641  audit/check_threshold.py
2bf60920f958d01ae5d86ab0edec0850a61aca9c7af97e5cab6cf937c8f426ed  audit/test_threshold_audit.py
```

The checker verifies the final optima against the independent depth
certificates. It checks bounds and witnesses in the logs without replaying
every box split. In 53 of the 64 shared searches the local witness scored
below the independently restarted local optimum. A global bound was enough
to discard those jobs. Treating the bound as a local score would be wrong.
