#!/usr/bin/env python3
"""Refresh listed canonical sources, or compare them without writing (--check).

Requires the original workspace layout. Checkout-specific reader guides and
the two generated proof receipts are not blindly copied from that workspace.
"""
import argparse
import ast
from hashlib import sha256
from pathlib import Path
import runpy
import shutil

repo = Path(__file__).resolve().parent
workspace = repo.parents[2]
project = workspace / 'research/max-cover-sphere'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true', help='compare hashes without writing')
args = parser.parse_args()
names = (repo / 'EXPORT_FILES.txt').read_text().splitlines()
if len(names) != len(set(names)) or any(not n or Path(n).is_absolute() or '..' in Path(n).parts for n in names):
    raise SystemExit('Invalid or duplicate export path')
curated = {'lean-knowledge/CATALOGUE.md', 'lean-knowledge/README.md',
           'research/max-cover-sphere/audit/REPRODUCIBILITY.md',
           'lean-knowledge/verification.json', 'research/max-cover-sphere/formal/verification.json'}
if curated.intersection(names):
    raise SystemExit('Checkout-specific guides and audit receipts must not be overwritten')
if not (project / 'paper/fixed-dimension/review_bundle.py').is_file():
    raise SystemExit('Maintainer export needs the original development workspace; '
                     'use run_geometry_audits.py to test this distribution.')

# Check both the paper's 13 roots and its static local import closure. Additional
# listed sources are intentional historical extras and are retained.
review = runpy.run_path(str(project / 'paper/fixed-dimension/review_bundle.py'))
# Parse rather than execute the standalone runner.
tree = ast.parse((repo / 'run_geometry_audits.py').read_text())
checks = next(ast.literal_eval(node.value) for node in tree.body
              if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'CHECKS' for t in node.targets))
if checks != review['CHECKS']:
    raise SystemExit('Standalone audit list differs from the manuscript review bundle')
closure = {'research/max-cover-sphere/' + p.relative_to(project).as_posix()
           for p in review['python_sources']()}
missing = sorted(closure - set(names))
if missing:
    raise SystemExit('Missing manuscript Python closure from allowlist:\n' + '\n'.join(missing))
for name in names:
    if not (workspace / name).is_file():
        raise SystemExit(f'Missing canonical source: {workspace / name}')
if args.check:
    different = []
    for name in names:
        source, target = workspace / name, repo / name
        digest = lambda p: sha256(p.read_bytes()).hexdigest()
        if not target.is_file():
            different.append(f'{name}: missing from checkout; source sha256 {digest(source)}')
        elif digest(source) != digest(target):
            different.append(f'{name}: source {digest(source)} checkout {digest(target)}')
    if different:
        print('\n'.join(different))
        raise SystemExit(f'{len(different)} listed files differ')
    print(f'PASS: {len(names)} source hashes match; {len(closure)} manuscript Python closure files listed')
else:
    for name in names:
        target = repo / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(workspace / name, target)
    print(f'Exported {len(names)} listed files; {len(closure)} manuscript Python closure files listed. Re-run audits and review the diff.')
