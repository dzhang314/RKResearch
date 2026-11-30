#!/usr/bin/env python3
"""Check the direct frozen two-reverse one-forward dispatch inputs without writing files."""
from hashlib import sha256
from pathlib import Path

root=Path(__file__).resolve().parent
rows=(root/"PINNED.tsv").read_text().splitlines()
assert rows[0]=="packet\tmanifest_sha256"
for row in rows[1:]:
    packet,digest=row.split("\t")
    assert Path(packet).name==packet and len(digest)==64
    folder=root.parent/packet
    manifest=folder/"SHA256SUMS"
    assert sha256(manifest.read_bytes()).hexdigest()==digest,packet
    count=0
    for line in manifest.read_text().splitlines():
        key,name=line.split(maxsplit=1)
        name=name.removeprefix("*")
        target=folder/name
        assert sha256(target.read_bytes()).hexdigest()==key,(packet,name)
        count+=1
    assert count>0
    print(packet,count)
print(f"Verified {len(rows)-1} frozen direct packet manifests and all entries.")

