#!/usr/bin/env python3
"""Verify public input bytes, optionally against a separate read-only public checkout."""
from hashlib import sha256
from os import environ
from pathlib import Path

here = Path(__file__).resolve().parent
root = Path(environ.get("RK_RESEARCH_INPUTS", str(here.parent))).resolve()
rows = (here / "PINNED.tsv").read_text().splitlines()
assert rows[0] == "packet\tmanifest_sha256"
for row in rows[1:]:
    packet, expected = row.split("\t")
    assert Path(packet).name == packet and len(expected) == 64
    folder = root / packet
    manifest = folder / "SHA256SUMS"
    assert sha256(manifest.read_bytes()).hexdigest() == expected, packet
    count = 0
    for line in manifest.read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        name = name.removeprefix("*")
        assert (folder / name).is_file(), (packet, name)
        assert sha256((folder / name).read_bytes()).hexdigest() == digest, (packet, name)
        count += 1
    assert count
    print(packet, count)
print(f"Verified {len(rows) - 1} frozen public direct input manifests and all entries.")
