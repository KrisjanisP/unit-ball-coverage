"""Fail-closed Lean build, theorem audit, and source-bound verification receipt."""

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def fingerprints(project):
    files = {}
    for label, root in [('library', ROOT), ('project', project)]:
        if label == 'project' and root == ROOT:
            continue
        paths = [p for p in root.rglob('*.lean') if '.lake' not in p.relative_to(root).parts]
        paths += [root / name for name in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
                  if (root / name).exists()]
        if root == ROOT:
            paths += [ROOT / 'catalogue.json', ROOT / 'audit.py']
        for path in paths:
            files[f'{label}/{path.relative_to(root)}'] = hashlib.sha256(path.read_bytes()).hexdigest()
    return dict(sorted(files.items()))


def validate_receipt(receipt, project):
    catalogue = json.loads((ROOT / 'catalogue.json').read_text())
    expected = {r['name'] for r in catalogue['results']}
    if receipt.get('status') != 'kernel_checked':
        raise RuntimeError('No successful current Lean receipt')
    if {t['name'] for t in receipt['theorems']} != expected:
        raise RuntimeError('Receipt theorem list differs from the catalogue')
    if receipt['source_sha256'] != fingerprints(project):
        raise RuntimeError('Receipt hashes differ from current sources/configuration')
    if receipt['mathlib_revision'] != catalogue['mathlib_revision']:
        raise RuntimeError('Receipt mathlib revision differs from the catalogue')
    for theorem in receipt['theorems']:
        if set(theorem['axioms']) - set(catalogue['allowed_axioms']):
            raise RuntimeError(f"Unreviewed dependencies: {theorem['name']}")
    return True


def audit_project(project=ROOT):
    project = Path(project).resolve()
    catalogue = json.loads((ROOT / 'catalogue.json').read_text())
    result = {'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'status': 'failed', 'project': str(project), 'theorems': []}

    def run(args):
        command = subprocess.run(args, cwd=project, capture_output=True, text=True)
        print(command.stdout, end='')
        print(command.stderr, end='', file=sys.stderr)
        if command.returncode:
            raise RuntimeError(f"Command failed ({command.returncode}): {' '.join(args)}")
        return command.stdout + command.stderr

    try:
        if not shutil.which('lean') or not shutil.which('lake'):
            result['status'] = 'blocked'
            raise RuntimeError('Lean/Lake unavailable; use the host environment draft workflow')
        for root in {ROOT, project}:
            if (root / 'lean-toolchain').read_text().strip() != catalogue['lean_toolchain']:
                raise RuntimeError(f'Toolchain pin mismatch: {root}')
            for source in root.rglob('*.lean'):
                if '.lake' in source.relative_to(root).parts:
                    continue
                if re.search(r'\b(sorry|admit|axiom|native_decide)\b', source.read_text()):
                    raise RuntimeError(f'Unreviewed proof escape hatch in {source}')
        manifest = json.loads((project / 'lake-manifest.json').read_text())
        mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
        if mathlib['rev'] != catalogue['mathlib_revision']:
            raise RuntimeError('Resolved mathlib revision differs from the catalogue')
        result['mathlib_revision'] = mathlib['rev']
        result['lean_version'] = run(['lake', 'env', 'lean', '--version']).strip()
        run(['lake', 'build'])
        output = run(['lake', 'env', 'lean', str(ROOT / 'Audit.lean')])
        for record in catalogue['results']:
            theorem = record['name']
            match = re.search(re.escape(theorem) + r"[^\n]*depends on axioms:\s*\[([^\]]*)\]", output)
            no_axioms = re.search(re.escape(theorem) + r"[^\n]*does not depend on any axioms", output)
            if match:
                axioms = {a.strip() for a in match.group(1).split(',') if a.strip()}
            elif no_axioms:
                axioms = set()
            else:
                raise RuntimeError(f'No recognized dependency audit for {theorem}')
            if axioms - set(catalogue['allowed_axioms']):
                raise RuntimeError(f'Unreviewed dependencies for {theorem}: {sorted(axioms)}')
            result['theorems'].append({'name': theorem, 'axioms': sorted(axioms)})
        result['source_sha256'] = fingerprints(project)
        result['status'] = 'kernel_checked'
        validate_receipt(result, project)
    except (RuntimeError, OSError, KeyError, StopIteration, json.JSONDecodeError) as error:
        result['status'] = 'blocked' if result['status'] == 'blocked' else 'failed'
        result['reason'] = str(error)
        print(result['reason'], file=sys.stderr)
    for target in {ROOT / 'verification.json', project / 'verification.json'}:
        target.write_text(json.dumps(result, indent=2) + '\n')
    if result['status'] == 'kernel_checked':
        print(f"PASS: {len(result['theorems'])} catalogue results built and dependency-audited; current hashes recorded")
    return 0 if result['status'] == 'kernel_checked' else 2


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--project', type=Path, default=ROOT)
    raise SystemExit(audit_project(parser.parse_args().project))
