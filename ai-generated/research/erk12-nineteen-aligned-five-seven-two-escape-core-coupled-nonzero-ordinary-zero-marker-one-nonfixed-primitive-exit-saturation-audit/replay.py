#!/usr/bin/env python3
# Append-only replay of the historic certificate without its optional discriminant factor.
from hashlib import sha256
from pathlib import Path
old=Path(__file__).resolve().parent.parent/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit'/'replay.py'
raw=old.read_bytes()
assert sha256(raw).hexdigest()=='3fb103f8887e93f5918065df8895fe7998348127c4bbf7f020e71a3a52a74fd3'
oldline=b'guard=L*j*guardq*U*A*(e*e-4*j)'
newline=b'guard=L*j*guardq*U*A'
assert raw.count(oldline)==1
exec(compile(raw.replace(oldline,newline,1),str(old),'exec'),{'__name__':'__main__','__file__':str(old)})
