#!/usr/bin/env python3
from hashlib import sha256
from itertools import product
from os import environ, pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
roots=[here.parent]+[Path(x) for x in environ.get("RK_M5_INPUT_ROOTS","").split(pathsep) if x]
for table,count in (("PINNED.tsv",6),("SUBSIDIARY.tsv",3)):
    rows=(here/table).read_text().splitlines()
    assert rows[0]=="packet\tmanifest_sha256" and len(rows)==count+1
    for row in rows[1:]:
        k,digest=row.split("\t")
        assert Path(k).name==k and len(digest)==64
        places=[p/k for p in roots if (p/k/"SHA256SUMS").is_file()]
        p=next(p for p in places if sha256((p/"SHA256SUMS").read_bytes()).hexdigest()==digest)
        n=0
        for t in (p/"SHA256SUMS").read_text().splitlines():
            sha,name=t.split(maxsplit=1)
            name=name.removeprefix("*")
            assert not Path(name).is_absolute() and ".." not in Path(name).parts
            assert sha256((p/name).read_bytes()).hexdigest()==sha, (k,name)
            n+=1
        assert n
        print(k,n)
    print(table,count,"verified packet manifests")
part={}
for k,z in product(range(4),range(3)):
    if k==3: why="three-core"
    elif k==0: why="core-free"
    elif z==0:
        assert 11-k>7
        why="zero forward core"
    else: why="physical positive-core cell"
    part.setdefault(why,[]).append((k,z))
assert part["physical positive-core cell"]==[(1,1),(1,2),(2,1),(2,2)]
assert [len(part[k]) for k in ("three-core","core-free","zero forward core","physical positive-core cell")]==[3,3,2,4]
print("original M5: 3 three-core, 3 core-free, 2 zero-forward and 4 positive-core rank combinations covered")
