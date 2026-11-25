#!/usr/bin/env python3
"""Refresh explicitly listed source files from the canonical local workspace."""
from pathlib import Path
import shutil

repo = Path(__file__).resolve().parent
workspace = repo.parents[2]
for name in (repo / 'EXPORT_FILES.txt').read_text().splitlines():
    source, target = workspace / name, repo / name
    if not source.is_file():
        raise SystemExit(f'Missing canonical source: {source}')
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)
print('Exported listed files. Re-run both audits and review the diff before committing.')
