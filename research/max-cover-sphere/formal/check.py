"""Check the shared library through this project's pinned Lake workspace."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[2] / 'lean-knowledge'))
from audit import audit_project

if __name__ == '__main__':
    raise SystemExit(audit_project(ROOT))
