#!/usr/bin/env python3
"""Cold exact replay of all three origin packets, in proof order."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv

assert argv[1:] in ([],['direct'])
p=Path(__file__).resolve().parent
search=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(p.parent)).split(pathsep))
for line in (p/'PINNED.tsv').read_text().splitlines()[1:]:
    name,h=line.split('\t')
    d=next(r/name for r in search if (r/name/'SHA256SUMS').is_file() and
           sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
    got=check_output(['bash',str(d/'replay.sh'),*argv[1:]],cwd=d)
    assert got==(d/'replay.txt').read_bytes(),(name,sha256(got).hexdigest())
    print(name,'exact receipt match',sha256(got).hexdigest(),flush=True)
print('The complete guarded original numeric-origin reverse-core chart is excluded.')
