#!/usr/bin/env python3
"""Check module headers and line limits in tracked Lean files and source archives."""

import hashlib
import re
import subprocess
import tarfile
from pathlib import Path, PurePosixPath

MODULE = re.compile(rb"module\b")
MISSING_HEADER = "missing module header"
LEGACY_HEADERS = "ai-generated/tools/legacy-lean-module-headers.tsv"
LEGACY_HEADERS_SHA256 = "375bf460ee2dc5746e24b3f9fdd3b64ac28c554a1bb716fe732a16f10daa5a92"
LEGACY_COLUMNS = "path\tsource_sha256\tmanifest\tmanifest_sha256\tverified_snapshot_commit"

def has_module_header(data: bytes) -> bool:
    """Allow whitespace and ordinary nested comments before the first token."""
    i = 3 if data.startswith(b"\xef\xbb\xbf") else 0
    while i < len(data):
        if data[i:i + 1].isspace():
            i += 1
        elif data.startswith(b"--", i):
            j = data.find(b"\n", i + 2)
            i = len(data) if j < 0 else j + 1
        elif data.startswith(b"/-", i) and not data.startswith(b"/-!", i):
            i += 2
            depth = 1
            while depth and i < len(data):
                if data.startswith(b"/-", i):
                    depth += 1
                    i += 2
                elif data.startswith(b"-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            return MODULE.match(data, i) is not None
    return False

def reasons(name: str, data: bytes) -> list[str]:
    n = data.count(b"\n") + bool(data and not data.endswith(b"\n"))
    result = [f"{n} physical lines; maximum is 10000"] if n > 10000 else []
    if Path(name).name != "lakefile.lean" and not has_module_header(data):
        result.append(MISSING_HEADER)
    return result

def read_regular(root: Path, name: str) -> bytes:
    """Do not follow symlinks when validating a historical exception."""
    canonical = root.resolve() / name
    if canonical.resolve(strict=True) != canonical or not canonical.is_file():
        raise ValueError(f"{name} is not a regular file at its tracked path")
    return canonical.read_bytes()


def load_legacy_headers(data: bytes) -> dict[str, tuple[str, str, str]]:
    """Read the fixed list of legacy standalone replay inputs, not a path glob."""
    if hashlib.sha256(data).hexdigest() != LEGACY_HEADERS_SHA256:
        raise ValueError("historical exception list SHA-256 mismatch")
    header, *rows = data.decode("ascii").splitlines()
    if header != LEGACY_COLUMNS or len(rows) != 28:
        raise ValueError("unexpected historical exception list schema or row count")
    entries = {}
    for row in rows:
        name, source_hash, manifest, manifest_hash, commit = row.split("\t")
        path, seal = PurePosixPath(name), PurePosixPath(manifest)
        if (
            name in entries
            or not name.startswith("ai-generated/research/")
            or not name.endswith(".lean")
            or seal.name != "SHA256SUMS"
            or not path.is_relative_to(seal.parent)
            or str(path) != name
            or str(seal) != manifest
            or ".." in (*path.parts, *seal.parts)
            or not all(re.fullmatch(r"[0-9a-f]{64}", h) for h in (source_hash, manifest_hash))
            or not re.fullmatch(r"[0-9a-f]{40}", commit)
        ):
            raise ValueError(f"invalid historical exception row for {name}")
        entries[name] = (source_hash, manifest, manifest_hash)
    return entries


def tracked_lean_reasons(name, data, legacy, read_manifest):
    result = reasons(name, data)
    if name not in legacy:
        return result, False
    expected, manifest, manifest_hash = legacy[name]
    if MISSING_HEADER not in result:
        return result + ["stale historical module-header exception"], False
    if hashlib.sha256(data).hexdigest() != expected:
        return result + ["historical source SHA-256 mismatch"], False
    try:
        seal = read_manifest(manifest)
    except (OSError, ValueError) as exc:
        return result + [f"cannot read historical bundle checksum: {exc}"], False
    if hashlib.sha256(seal).hexdigest() != manifest_hash:
        return result + ["historical bundle checksum SHA-256 mismatch"], False
    leaf = PurePosixPath(name).relative_to(PurePosixPath(manifest).parent)
    if seal.splitlines().count(f"{expected}  {leaf}".encode("ascii")) != 1:
        return result + ["historical bundle checksum has no unique matching source row"], False
    result.remove(MISSING_HEADER)
    return result, True


def main() -> int:
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).rstrip("\n"))
    try:
        legacy = load_legacy_headers(read_regular(root, LEGACY_HEADERS))
    except (OSError, ValueError) as exc:
        print(f"{LEGACY_HEADERS}: {exc}")
        return 1
    listing = subprocess.check_output(["git", "-C", root, "ls-files", "-z", "--", "*.lean", "*.tar.gz"])
    problems = []
    count = 0
    accepted = 0
    unseen = set(legacy)
    for raw in listing.split(b"\0"):
        if not raw:
            continue
        name = raw.decode()
        path = root / name
        unseen.discard(name)
        if path.is_symlink():
            problems.append((name, "source path is a symbolic link"))
            continue
        if name.endswith(".lean"):
            count += 1
            if name in legacy:
                try:
                    data = read_regular(root, name)
                except (OSError, ValueError) as exc:
                    problems.append((name, str(exc)))
                    continue
            else:
                data = path.read_bytes()
            issues, grandfathered = tracked_lean_reasons(
                name, data, legacy, lambda path: read_regular(root, path)
            )
            problems.extend((name, why) for why in issues)
            accepted += grandfathered
        elif name.endswith(".tar.gz"):
            with tarfile.open(path) as tar:
                for item in tar:
                    if not item.name.endswith(".lean"):
                        continue
                    count += 1
                    where = f"{name}::{item.name}"
                    if not item.isfile():
                        problems.append((where, "archive source is not a regular file"))
                        continue
                    with tar.extractfile(item) as stream:
                        problems.extend((where, why) for why in reasons(item.name, stream.read()))
    problems.extend((name, "unused historical module-header exception") for name in sorted(unseen))
    for where, why in problems:
        print(f"{where}: {why}")
    print(f"Checked {count:,} Lean sources; {len(problems):,} issues; "
          f"{accepted:,} hash-pinned legacy headers.")
    return int(bool(problems))

if __name__ == "__main__":
    raise SystemExit(main())
