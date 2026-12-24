"""Fail-closed Lean build, theorem audit, and source-bound verification receipt.

Builds the `Lumii` and `MaxCover` libraries of this Lake package, checks the
catalogue and project examples through `Audit.lean`, and writes
`verification.json` with source hashes, dependency pins, and audit provenance.
Files under `drafts/` are neither hashed nor allowed to be imported.
"""

import argparse
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXCLUDED = {'.lake', 'drafts'}
LIBRARIES = {'Lumii', 'MaxCover'}
CONFIG = ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'catalogue.json', 'check.py')
ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
# Simple dotted identifiers, including Unicode letters and subscripts. Lean
# itself checks the exact identifier grammar when it parses the generated code.
IDENT = r"[^\W\d][\w'!?]*"
NAME = re.compile(rf"(?:{IDENT}\.)*{IDENT}")
IMPORT_PART = rf"(?:{IDENT}|«[^»\n]+»)"
IMPORT = re.compile(rf"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?"
                    rf"(\.lake\b|{IMPORT_PART}(?:\.{IMPORT_PART})*)", re.M)
COMMENT_OR_LITERAL = re.compile(r'--|/-|"(?:\\.|[^"\\])*"|«[^»]*»', re.S)
BLOCK_DELIMITER = re.compile(r'/-|-/')
AXIOM_REPORT = re.compile(
    r"'([^\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def checked_sources():
    def unreadable(error):
        raise error

    sources = []
    for dirname, dirs, files in os.walk(ROOT, onerror=unreadable):
        dirs[:] = [d for d in dirs if d not in EXCLUDED]
        for d in dirs:
            path = Path(dirname) / d
            if path.is_symlink():
                raise RuntimeError(f'Symbolic link in checked source tree: {path}')
        for filename in files:
            if not filename.endswith('.lean'):
                continue
            path = Path(dirname) / filename
            if path.is_symlink() or not path.is_file():
                raise RuntimeError(f'Not a regular checked source: {path}')
            relative = path.relative_to(ROOT)
            parts = relative.with_suffix('').parts
            if relative != Path('Audit.lean') and (
                parts[0] not in LIBRARIES
                or any(part in EXCLUDED or not re.fullmatch(IDENT, part) for part in parts)
            ):
                raise RuntimeError(f'Checked source outside the supported library paths: {relative}')
            sources.append(path)
    return sorted(sources)


def source_modules(hashes):
    return {'.'.join(Path(path).with_suffix('').parts)
            for path in hashes if path.endswith('.lean') and path != 'Audit.lean'}


def fingerprints():
    paths = checked_sources() + [ROOT / name for name in CONFIG]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


def named_records(records, label):
    by_name = {}
    for record in records:
        name = record['name']
        if name in by_name:
            raise RuntimeError(f'Duplicate {label} entry: {name}')
        by_name[name] = record
    return by_name


def without_comments(text):
    """Mask Lean comments, keeping line numbers and ignoring markers in literals."""
    pieces = []
    pos = 0
    while match := COMMENT_OR_LITERAL.search(text, pos):
        pieces.append(text[pos:match.start()])
        token = match[0]
        pos = match.end()
        if token == '--':
            newline = text.find('\n', pos)
            pos = len(text) if newline == -1 else newline
        elif token == '/-':
            depth = 1
            while depth:
                marker = BLOCK_DELIMITER.search(text, pos)
                if marker is None:
                    raise RuntimeError('Unterminated Lean block comment')
                depth += 1 if marker[0] == '/-' else -1
                pos = marker.end()
        else:
            pieces.append(token)
            continue
        pieces.append(re.sub(r'[^\n]', ' ', text[match.start():pos]))
    pieces.append(text[pos:])
    return ''.join(pieces)


def check_source(path):
    text = without_comments(path.read_text(encoding='utf-8'))
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b', text):
        raise RuntimeError(f'Unreviewed proof escape hatch in {path}')
    # Cheap pre-build guard. The probe also checks all actual imports with
    # Lean's header parser, including imports that are not line-oriented.
    for match in IMPORT.finditer(text):
        parts = re.findall(IMPORT_PART, match[1])
        if match[1] == '.lake' or any(part.strip('«»') in EXCLUDED for part in parts):
            raise RuntimeError(f'Checked source imports a draft or .lake module: {path}')


def audit_plan(catalogue):
    if set(catalogue['allowed_axioms']) != ALLOWED_AXIOMS:
        raise RuntimeError('Catalogue allowed_axioms differs from the fixed allowlist')
    theorems = named_records(catalogue['results'], 'catalogue')
    directives = {}
    seen = set()
    text = without_comments((ROOT / 'Audit.lean').read_text(encoding='utf-8'))
    for line_no, line in enumerate(text.split('\n'), 1):
        directive = re.match(r'\s*#print\s+axioms\b(.*)', line)
        if directive is None:
            continue
        match = re.fullmatch(rf'\s+({NAME.pattern})\s*(?:--.*)?', directive[1])
        if match is None:
            raise RuntimeError(f'Unsupported #print axioms directive at Audit.lean:{line_no}')
        name = match[1]
        if name in seen:
            raise RuntimeError(f'Duplicate audit entry: {name}')
        if name not in theorems and not name.startswith('MaxCover.'):
            raise RuntimeError(f'Audit entry is not in the catalogue or MaxCover: {name}')
        seen.add(name)
        directives[line_no] = name
    if missing := theorems.keys() - seen:
        raise RuntimeError(f"Missing #print axioms entries: {', '.join(sorted(missing))}")
    return theorems, directives, [name for name in directives.values() if name not in theorems]


def check_axioms(name, axioms):
    if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
        raise RuntimeError(f'Invalid dependency list for {name}')
    if unallowed := set(axioms) - ALLOWED_AXIOMS:
        raise RuntimeError(f'Unreviewed dependencies for {name}: {sorted(unallowed)}')


def pinned_toolchain(catalogue):
    pin = (ROOT / 'lean-toolchain').read_text().strip()
    if pin != catalogue['lean_toolchain']:
        raise RuntimeError(f'Toolchain pin mismatch: {ROOT}')
    return pin


def check_lean_version(pin, version):
    expected = re.fullmatch(r'leanprover/lean4:v([\w.-]+)', pin)
    actual = re.fullmatch(r'Lean \(version ([^,\s]+), [^\r\n]+\)', version)
    if expected is None or actual is None or actual[1] != expected[1]:
        raise RuntimeError(f'Lean compiler does not match {pin}: {version}')


def manifest_dependencies(catalogue):
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    directory = Path(manifest['packagesDir'])
    if directory.is_absolute() or '..' in directory.parts or not directory.parts:
        raise RuntimeError('Unsupported Lake packages directory')
    revisions = {}
    for name, package in named_records(manifest['packages'], 'Lake package').items():
        revision = package['rev']
        if (package['type'] != 'git' or not re.fullmatch(r'[A-Za-z0-9_-]+', name)
                or not re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', revision)):
            raise RuntimeError(f'Unsupported Lake package pin: {name}')
        revisions[name] = revision
    if 'mathlib' not in revisions or revisions['mathlib'] != catalogue['mathlib_revision']:
        raise RuntimeError('Resolved mathlib revision differs from the catalogue')
    return ROOT / directory, revisions


def check_checkouts(run, directory, revisions):
    actual = {}
    for name, revision in revisions.items():
        path = directory / name
        if not path.is_dir() or path.resolve() != path:
            raise RuntimeError(f'Missing or redirected Lake checkout: {path}')
        git = ['git', '-C', str(path)]
        if Path(run(git + ['rev-parse', '--show-toplevel'], quiet=True).rstrip('\n')) != path:
            raise RuntimeError(f'Not the root of a Git checkout: {path}')
        head = run(git + ['rev-parse', '--verify', 'HEAD'], quiet=True).strip()
        if head != revision:
            raise RuntimeError(f'Lake checkout {name} has HEAD {head}, expected {revision}')
        if run(git + ['status', '--porcelain=v1', '--untracked-files=all',
                      '--ignore-submodules=none'], quiet=True):
            raise RuntimeError(f'Dirty Lake checkout: {path}')
        actual[name] = head
    return actual


def module_probe(theorems, examples, sources=()):
    # Compile each literal block separately so the Lean code generator's
    # recursion depth does not grow with the size of the audit.
    def blocks(literals):
        size = 128
        for start in range(0, len(literals), size):
            yield ', '.join(literals[start:start + size])

    paths = [json.dumps(str(p), ensure_ascii=False) for p in sources]
    build = json.dumps(str(ROOT / '.lake/build/lib/lean'), ensure_ascii=False)
    names = []
    for name in [*theorems, *examples]:
        if NAME.fullmatch(name) is None:
            raise RuntimeError(f'Unsupported Lean name in audit: {name}')
        names.append(f'`{name}')
    command = '''
open Lean in
run_cmd do
  let env ← getEnv
'''
    forbidden = r'''  let forbidden := fun (n : Name) => n.components.any fun part =>
    let text := part.toString (escape := false)
    text == "drafts" || text == ".lake" || text == "." || text == ".." ||
      text.contains '/' || text.contains '\\'
'''
    probe = ['import Lumii\nimport MaxCover\n', command, forbidden, f'''  let localBuild : System.FilePath := {build}
  for mod in env.header.moduleNames do
    if forbidden mod then throwError "forbidden imported module {{mod}}"
    let path ← findOLean mod
    if mod.getRoot == `Lumii || mod.getRoot == `MaxCover then
      let expected := modToFilePath localBuild mod "olean"
      if (← realPathNormalized path) != expected then
        throwError "nonlocal artifact for {{mod}}: {{path}}"
      IO.println s!"LOCAL {{mod}}"
    else if localBuild.components.isPrefixOf path.normalize.components then
      throwError "unexpected module from the project's build directory: {{mod}}"
''']
    for block in blocks(paths):
        probe.extend([command, forbidden, f'''  for path in (#[{block}] : Array String) do
    let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile path) (some path)
    if messages.hasErrors then throwError "invalid import header in {{path}}"
    for imp in imports do
      if forbidden imp.module then throwError "forbidden import {{imp.module}} in {{path}}"
      if (env.getModuleIdx? imp.module).isNone then
        throwError "import {{imp.module}} in {{path}} not covered by the checked libraries"
'''])
    for block in blocks(names):
        probe.extend([command, f'''  for n in (#[{block}] : Array Name) do
    let resolved ← Lean.Elab.Command.liftCoreM <| Lean.resolveGlobalConstNoOverloadCore n
    let some i := env.getModuleIdxFor? resolved | throwError "no imported owner for {{resolved}}"
    IO.println s!"MODULE {{n}} {{env.header.moduleNames[i.toNat]!}}"
    IO.println s!"RESOLVED {{n}} {{resolved}}"
'''])
    return ''.join(probe)


def check_owner(record, theorems, local_modules):
    name = record['name']
    resolved = record.get('resolved_name')
    module = record.get('module')
    if not isinstance(resolved, str) or NAME.fullmatch(resolved) is None:
        raise RuntimeError(f'Invalid resolved name for {name}: {resolved}')
    if not isinstance(module, str) or module not in local_modules:
        raise RuntimeError(f'Invalid owner module for {name}: {module}')
    if name in theorems:
        if resolved != name or module != theorems[name]['module']:
            raise RuntimeError(f'{name} resolved to {resolved} in {module}, not its catalogue declaration')
    elif not name.startswith('MaxCover.'):
        raise RuntimeError(f'Invalid project example name: {name}')
    elif resolved == name:
        if module.split('.')[0] != 'MaxCover':
            raise RuntimeError(f'Direct example {name} is not owned by MaxCover: {module}')
    # Compatibility exports report the Lumii constant and its actual owner,
    # not the MaxCover file containing the export.
    elif (not resolved.startswith('Lumii.') or module.split('.')[0] != 'Lumii'
          or (resolved in theorems and module != theorems[resolved]['module'])):
        raise RuntimeError(f'Example alias {name} has invalid target {resolved} in {module}')


def check_modules(output, theorems, examples, expected_modules=None):
    if expected_modules is None:
        expected_modules = source_modules(fingerprints())
    local, modules, resolved = set(), {}, {}
    tables = {'MODULE': modules, 'RESOLVED': resolved}
    for line in output.splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0] == 'LOCAL':
            module = fields[1]
            if module in local:
                raise RuntimeError(f'Duplicate local module from Lean: {module}')
            local.add(module)
            continue
        if len(fields) != 3 or fields[0] not in tables:
            raise RuntimeError(f'Unrecognized Lean module probe output: {line}')
        kind, name, value = fields
        table = tables[kind]
        if name in table:
            raise RuntimeError(f'Duplicate {kind} entry from Lean: {name}')
        table[name] = value
    if local != expected_modules:
        raise RuntimeError(f'Lean environment differs from checked source modules; '
                           f'missing: {sorted(expected_modules - local)}; '
                           f'unexpected: {sorted(local - expected_modules)}')
    names = theorems.keys() | set(examples)
    if modules.keys() != names or resolved.keys() != names:
        raise RuntimeError('Lean module probe names differ from the requested names')
    owners = {name: {'name': name, 'resolved_name': resolved[name], 'module': modules[name]}
              for name in [*theorems, *examples]}
    for record in owners.values():
        check_owner(record, theorems, local)
    return owners


def parse_dependencies(output, directives, resolved, source):
    # Lean prints the resolved constant, not the name passed to #print axioms.
    # Use the JSON source positions to distinguish MaxCover exports from their
    # original Lumii declarations, and check both exact names independently.
    audited = {}
    for line in io.StringIO(output):
        message = json.loads(line)
        data = message['data']
        if message['severity'] == 'error':
            raise RuntimeError(f'Lean reported an error during the dependency audit: {data}')
        if message['severity'] != 'information':
            print(data, file=sys.stderr)
            continue
        line_no = message['pos']['line']
        requested = directives.get(line_no) if message['fileName'] == str(source) else None
        match = AXIOM_REPORT.fullmatch(data)
        if requested is None:
            if match is not None:
                raise RuntimeError(f'Unexpected dependency audit: {data}')
            continue
        if requested in audited:
            raise RuntimeError(f'Duplicate dependency audit for {requested}')
        owner = resolved[requested]
        # A legacy name-only map is usable for parsing reports in isolation,
        # but cannot form a valid receipt (it has no owner module).
        resolved_name = owner if isinstance(owner, str) else owner['resolved_name']
        if match is None or match[1] != resolved_name:
            raise RuntimeError(f'Unexpected dependency audit for {requested}: {data}')
        axioms = [] if match[2] is None else [a.strip() for a in match[2].split(',')]
        check_axioms(requested, axioms)
        if isinstance(owner, str):
            audited[requested] = {'name': requested, 'axioms': sorted(axioms)}
        else:
            audited[requested] = {**owner, 'directive_line': line_no, 'axioms': sorted(axioms)}
    if missing := set(directives.values()) - audited.keys():
        raise RuntimeError(f"No recognized dependency audit for: {', '.join(sorted(missing))}")
    return audited


def validate_receipt(receipt):
    if receipt.get('status') != 'kernel_checked':
        raise RuntimeError('No successful current Lean receipt')
    catalogue = json.loads((ROOT / 'catalogue.json').read_text())
    theorems, directives, examples = audit_plan(catalogue)
    audited_theorems = named_records(receipt['theorems'], 'receipt theorem')
    audited_examples = named_records(receipt['examples'], 'receipt example')
    if audited_theorems.keys() != theorems.keys():
        raise RuntimeError('Receipt theorem list differs from the catalogue')
    if audited_examples.keys() != set(examples):
        raise RuntimeError('Receipt example list differs from Audit.lean')
    if receipt['mathlib_revision'] != catalogue['mathlib_revision']:
        raise RuntimeError('Receipt mathlib revision differs from the catalogue')
    _, revisions = manifest_dependencies(catalogue)
    if receipt.get('dependency_revisions') != revisions:
        raise RuntimeError('Receipt dependency revisions differ from the Lake manifest')
    check_lean_version(pinned_toolchain(catalogue), receipt['lean_version'])
    current_hashes = fingerprints()
    if receipt['source_sha256'] != current_hashes:
        raise RuntimeError('Receipt hashes differ from current sources/configuration')
    local_modules = source_modules(current_hashes)
    if receipt.get('local_modules') != sorted(local_modules):
        raise RuntimeError('Receipt module list differs from the checked source modules')
    for line_no, name in directives.items():
        record = audited_theorems[name] if name in theorems else audited_examples[name]
        if type(record.get('directive_line')) is not int or record['directive_line'] != line_no:
            raise RuntimeError(f'Receipt directive line differs from Audit.lean for {name}')
        check_owner(record, theorems, local_modules)
        check_axioms(name, record['axioms'])
    return True


def audit():
    result = {'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'status': 'failed', 'project': str(ROOT), 'theorems': [], 'examples': []}

    def run(args, *, source=None, quiet=False):
        command = subprocess.run(args, input=source, cwd=ROOT,
                                 capture_output=True, encoding='utf-8')
        if not quiet:
            print(command.stdout, end='')
        print(command.stderr, end='', file=sys.stderr)
        if command.returncode:
            if quiet:
                for line in command.stdout.splitlines():
                    if not line.startswith(('LOCAL ', 'MODULE ', 'RESOLVED ')):
                        print(line, file=sys.stderr)
            raise RuntimeError(f"Command failed ({command.returncode}): {' '.join(args)}")
        return command.stdout

    try:
        if not shutil.which('lean') or not shutil.which('lake'):
            result['status'] = 'blocked'
            raise RuntimeError('Lean/Lake unavailable; use the host environment draft workflow')
        initial_hashes = fingerprints()
        catalogue = json.loads((ROOT / 'catalogue.json').read_text())
        pin = pinned_toolchain(catalogue)
        theorems, directives, examples = audit_plan(catalogue)
        sources = [ROOT / path for path in initial_hashes if path.endswith('.lean')]
        for source in sources:
            check_source(source)
        local_modules = source_modules(initial_hashes)
        directory, revisions = manifest_dependencies(catalogue)
        result['mathlib_revision'] = revisions['mathlib']
        result['lean_version'] = run(['lake', 'env', 'lean', '--version']).strip()
        check_lean_version(pin, result['lean_version'])
        run(['lake', 'build'])
        check_checkouts(run, directory, revisions)
        output = run(['lake', 'env', 'lean', '--stdin'],
                     source=module_probe(theorems, examples, sources), quiet=True)
        resolved = check_modules(output, theorems, examples, local_modules)
        audit_source = ROOT / 'Audit.lean'
        output = run(['lake', 'env', 'lean', '--json', str(audit_source)], quiet=True)
        audited = parse_dependencies(output, directives, resolved, audit_source)
        actual_revisions = check_checkouts(run, directory, revisions)
        proposed = {**result, 'status': 'kernel_checked',
                    'theorems': [audited[name] for name in theorems],
                    'examples': [audited[name] for name in examples],
                    'source_sha256': initial_hashes,
                    'local_modules': sorted(local_modules),
                    'dependency_revisions': actual_revisions}
        # Compare the pre-build hashes with a fresh snapshot after all checks.
        validate_receipt(proposed)
        result = proposed
    except (RuntimeError, OSError, KeyError, StopIteration, TypeError, ValueError) as error:
        result['status'] = 'blocked' if result['status'] == 'blocked' else 'failed'
        result['reason'] = str(error)
        print(result['reason'], file=sys.stderr)
    (ROOT / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
    if result['status'] == 'kernel_checked':
        print(f"PASS: {len(result['theorems'])} catalogue results built and dependency-audited; current hashes recorded")
    return 0 if result['status'] == 'kernel_checked' else 2


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    raise SystemExit(audit())
