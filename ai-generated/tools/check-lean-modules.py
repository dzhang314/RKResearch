#!/usr/bin/env python3
"""Check module headers and line limits in tracked Lean files and source archives."""

import re
import subprocess
import tarfile
from pathlib import Path

MODULE = re.compile(rb"module\b")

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
        result.append("missing module header")
    return result

def main() -> int:
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).rstrip("\n"))
    listing = subprocess.check_output(["git", "-C", root, "ls-files", "-z", "--", "*.lean", "*.tar.gz"])
    problems = []
    count = 0
    for raw in listing.split(b"\0"):
        if not raw:
            continue
        name = raw.decode()
        path = root / name
        if path.is_symlink():
            problems.append((name, "source path is a symbolic link"))
            continue
        if name.endswith(".lean"):
            count += 1
            problems.extend((name, why) for why in reasons(name, path.read_bytes()))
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
    for where, why in problems:
        print(f"{where}: {why}")
    print(f"Checked {count:,} Lean sources; {len(problems):,} issues.")
    return int(bool(problems))

if __name__ == "__main__":
    raise SystemExit(main())
