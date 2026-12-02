#!/usr/bin/env python3
"""Verify a locally pinned ERK12 literal split bundle; --run also replays it.

The default only reads files and git blobs. The caller must own the Lean
lease before --run. Never requests network, restores, or global settings.
"""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

PREFIX = 'STABLE_LITERAL_SPLIT'
DIGESTS = {
    'COLD_PACKETS': '3a84473fcd04885f24dd92e784b6880d6ed0c21547aba6de90888b5eb039c636',
    'COLD_PUBLIC': 'b3f17b1eb2fc743995ca5553d33e43ee2f108d43066d7fb087d533f8ea7d7340',
    'COLD_SOURCES': '3afbf899cfc56b98fd682775d1af7f3bac8cf90e29cc8ce5ac06180c6beed6f5',
    'STOCK_IMPORTS': '48ffea3e6024159cd87af49c3742c3ed99d631050b751ccbea6e7ab815acc9d2',
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(p, target):
    value = digest(p)
    if value != target:
        raise RuntimeError(f'Hash mismatch {p}: got {value}, expected {target}')


def rows(base, key):
    p = base / f'{PREFIX}_{key}.tsv'
    check(p, DIGESTS[key])
    with p.open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def object_path(module):
    return Path(*module.split('.')).with_suffix('.olean')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--toolchain', required=True, type=Path)
    parser.add_argument('--packages', required=True, type=Path,
                        help='Existing pinned Lake packages, with .lake/build/lib/lean per package')
    parser.add_argument('--upstream', type=Path,
                        help='Reuse just the two independently verified shared RKResearch leaves')
    parser.add_argument('--out', type=Path, help='New or empty directory, required for --run')
    parser.add_argument('--run', action='store_true')
    a = parser.parse_args()
    bundle, repo, toolchain, packages = (a.bundle.resolve(), a.repo.resolve(),
                                         a.toolchain.resolve(), a.packages.resolve())
    lean = toolchain / 'bin' / 'lean'
    if not lean.is_file():
        raise RuntimeError(f'Missing fixed Lean binary: {lean}')
    pack = rows(bundle, 'COLD_PACKETS')
    public = rows(bundle, 'COLD_PUBLIC')
    local = rows(bundle, 'COLD_SOURCES')
    stock = rows(bundle, 'STOCK_IMPORTS')
    libs = sorted(p.resolve() for p in packages.glob('*/.lake/build/lib/lean') if p.is_dir())
    for entry in stock:
        module = entry['stock-module']
        if not any((lib / object_path(module)).is_file()
                   for lib in [toolchain / 'lib' / 'lean'] + libs):
            raise RuntimeError(f'Required stock object is absent: {module}')
    packet_dirs, prior_packets = {}, {}
    for entry in pack:
        name = entry['packet']
        kind = entry['kind']
        if kind == 'reuse-public':
            folder = repo / 'ai-generated' / 'research' / name
        elif kind == 'publish':
            folder = bundle / name
        else:
            raise RuntimeError(f'Unknown packet placement {kind} for {name}')
        manifest = folder / 'SHA256SUMS'
        check(manifest, entry['manifest-sha256'])
        for line in manifest.read_text().splitlines():
            expected, filename = line.split('  ', 1)
            check(folder / filename, expected)
        depends = folder / 'LOCAL_DEPENDENCIES.tsv'
        if kind == 'publish' and depends.exists():
            with depends.open() as stream:
                for row in csv.DictReader(stream, delimiter='\t'):
                    if prior_packets.get(row['packet']) != row['manifest-sha256']:
                        raise RuntimeError(f'Publication dependency digest mismatch in {name}')
        packet_dirs[name] = folder
        prior_packets[name] = entry['manifest-sha256']
    upstream = a.upstream.resolve() if a.upstream else None
    for entry in public:
        src = repo / entry['source-path']
        check(src, entry['sha256'])
        blob = subprocess.check_output(
            ['git', '-C', str(repo), 'show', entry['commit'] + ':' + entry['source-path']])
        if hashlib.sha256(blob).hexdigest() != entry['sha256']:
            raise RuntimeError(f'Public git blob hash differs: {entry["module"]}')
        if upstream and entry['kind'] == 'shared-upstream':
            p = upstream / object_path(entry['module'])
            if not p.is_file():
                raise RuntimeError(f'Missing independently checked upstream object: {p}')
    for entry in local:
        check(packet_dirs[entry['packet']] / entry['file'], entry['sha256'])
    print(f'Exact-byte preflight passed: {len(pack)} packets, {len(public)} public/upstream rows, '
          f'{len(local)} source/audit rows, {len(stock)} stock imports.', flush=True)
    if not a.run:
        return
    if not a.out:
        parser.error('--run requires --out (new or empty, preferably on workspace storage)')
    out = a.out.resolve()
    if out.is_dir() and next(out.iterdir(), None) is not None:
        raise RuntimeError('Refusing nonempty --out: a cold replay must have a fresh overlay.')
    public_out, local_out, logs, tmp = [out / p for p in ('public', 'local', 'logs', 'tmp')]
    for directory in [public_out, local_out, logs, tmp]:
        directory.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    roots = [local_out, public_out] + ([upstream] if upstream else []) + libs
    env['LEAN_PATH'] = os.pathsep.join(map(str, roots))
    env['TMPDIR'] = str(tmp)

    def invoke(marker, src, root, dest=None, fresh_audit=False):
        cmd = ['timeout', '--kill-after=2s', '30s', str(lean), '-j1', '-M2200',
               '--root=' + str(root)]
        if dest:
            dest.parent.mkdir(parents=True, exist_ok=True)
            cmd.extend(['-o', str(dest)])
        cmd.append(str(src))
        result = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        logfile = logs / f'{marker}.log'
        logfile.write_text(result.stdout)
        if result.returncode:
            raise RuntimeError(f'Lean step {marker} failed (status {result.returncode}); see {logfile}')
        if fresh_audit:
            declared = re.findall(r'depends on axioms:\s*\[([^]]*)\]', result.stdout, re.S)
            axiom_free = 'does not depend on any axioms' in result.stdout
            if not declared and not axiom_free:
                raise RuntimeError(f'Fresh audit {marker} produced no axiom result.')
            for line in declared:
                found = {w.strip() for w in line.split(',') if w.strip()}
                if found - ALLOWED_AXIOMS:
                    raise RuntimeError(f'Unexpected axioms for {marker}: {found - ALLOWED_AXIOMS}')
        print(f'PASS {marker}', flush=True)

    for entry in public:
        src = repo / entry['source-path']
        check(src, entry['sha256'])
        module = entry['module']
        kind = entry['kind']
        if kind == 'shared-upstream' and upstream:
            print(f'REUSE independently checked {module}', flush=True)
            continue
        if kind == 'public-canonical':
            root, dest = repo / 'ai-generated' / 'lean', public_out / object_path(module)
        elif kind == 'public-research':
            root, dest = src.parent, local_out / object_path(module)
        elif kind == 'shared-upstream':
            root, dest = repo, public_out / object_path(module)
        else:
            raise RuntimeError(f'Unknown public replay kind {kind}')
        invoke(f'public-{entry["ordinal"]}-{module}', src, root, dest)

    for entry in local:
        src = packet_dirs[entry['packet']] / entry['file']
        check(src, entry['sha256'])
        fresh = entry['kind'] == 'fresh-audit'
        dest = None if fresh else local_out / src.with_suffix('.olean').name
        invoke(f'local-{entry["ordinal"]}-{src.stem}', src, src.parent, dest, fresh)
    print('Complete bounded serial replay passed.', flush=True)


if __name__ == '__main__':
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as err:
        print(str(err), file=sys.stderr)
        raise SystemExit(1)
