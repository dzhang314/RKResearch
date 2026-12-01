#!/usr/bin/env python3
"""Verify the exact mathematical endpoint manifests, allowing split private/public inputs."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
here = Path(__file__).resolve().parent
roots = tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
rows = (here / "PINNED.tsv").read_text().splitlines()
assert rows[0] == "packet\tmanifest_sha256"
for row in rows[1:]:
    packet, expected = row.split("\t")
    assert Path(packet).name == packet and len(expected) == 64
    folder = next((r/packet for r in roots if (r/packet/"SHA256SUMS").is_file()
                   and sha256((r/packet/"SHA256SUMS").read_bytes()).hexdigest()==expected),None)
    assert folder is not None, (packet,expected)
    for tag,path in (
        ('two-shared-arr-marked-fourth-zero-fifth-exclusion','quintic.txt'),
        ('two-shared-rrr-regular-fourth-zero-fifth-singular-exclusion','primitives.txt'),
    ):
        if packet.endswith(tag):
            src='coefficients.txt' if path=='quintic.txt' else 'primitive_coefficients.txt'
            assert (here/path).read_bytes()==(folder/src).read_bytes(),(packet,path)
    count=0
    for line in (folder/"SHA256SUMS").read_text().splitlines():
        actual, path = line.split(maxsplit=1)
        assert sha256((folder/path.removeprefix("*")).read_bytes()).hexdigest()==actual,(packet,path)
        count+=1
    assert count
    print(packet,count)
print(f"Verified {len(rows)-1} direct mathematical endpoint manifests and all entries.")
