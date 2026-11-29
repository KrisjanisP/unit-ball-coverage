#!/usr/bin/env python3
"""Run the manuscript's 14 finite geometry audits with stock Python."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / 'research/max-cover-sphere'
# Keep in sync with paper/fixed-dimension/review_bundle.py in the source tree.
CHECKS = ('stopped_circle_depth', 'stopped_partition', 'cutting_cell_predicates',
          'cutting_level_budget', 'cutting_greedy_net', 'cutting_trace_catalogue',
          'cutting_merge_net', 'cutting_merge_reduce', 'fixed_dimension_cap_lift',
          'affine_hull_coverage', 'rational_lens_brackets',
          'spatial_miss_peeling', 'spatial_reflected_lift', 'singleton_tip_transfer')
for name in CHECKS:
    cmd = [sys.executable, '-B', f'audit/check_{name}.py']
    if name == 'fixed_dimension_cap_lift':
        cmd.extend(('--mode', 'full'))
    print('+', ' '.join(cmd), flush=True)
    subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, PYTHONPATH=str(ROOT / 'src')), check=True)
