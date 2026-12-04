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
    count=0
    for line in (folder/"SHA256SUMS").read_text().splitlines():
        actual, path = line.split(maxsplit=1)
        assert sha256((folder/path.removeprefix("*")).read_bytes()).hexdigest()==actual,(packet,path)
        count+=1
    assert count
    print(packet,count)
print(f"Verified {len(rows)-1} direct mathematical endpoint manifests and all entries.")
direct = (here / "DIRECT.tsv").read_text().splitlines()
assert direct[0]=="repository_path\tsha256"
for row in direct[1:]:
    path,expected=row.split("\t")
    rel=Path(path)
    assert not rel.is_absolute() and ".." not in rel.parts and len(expected)==64
    found=next((r.parent.parent/rel for r in roots if (r.parent.parent/rel).is_file()
                and sha256((r.parent.parent/rel).read_bytes()).hexdigest()==expected),None)
    assert found is not None,(path,expected)
    print(path,1)
