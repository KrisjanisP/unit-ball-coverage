#!/usr/bin/env python3
"""Run the eight finite geometry audits from the exported project."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / 'research/max-cover-sphere'
CHECKS = ('stopped_circle_depth', 'stopped_partition', 'cutting_cell_predicates',
          'cutting_level_budget', 'cutting_greedy_net', 'fixed_dimension_cap_lift',
          'affine_hull_coverage', 'rational_lens_brackets')
for name in CHECKS:
    cmd = [sys.executable, '-B', f'audit/check_{name}.py']
    if name == 'fixed_dimension_cap_lift':
        cmd.extend(('--mode', 'full'))
    print('+', ' '.join(cmd), flush=True)
    subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, PYTHONPATH=str(ROOT / 'src')), check=True)
