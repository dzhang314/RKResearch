#!/usr/bin/env python3
"""Reuse pinned rounded-A repair exact helpers, without duplicating that packet."""
from pathlib import Path
import hashlib,json,sys
root=Path(__file__).resolve().parent
parent=root.parent/'verify.py'
src=parent.read_bytes()
assert hashlib.sha256(src).hexdigest()=='716aede5c320615c1703023f1e5e6c2900e6bf1db40204059a8a6d479b1f9df3'
namespace={'__name__':'_parent','__file__':str(parent)}
exec(compile(src,str(parent),'exec'),namespace)
supp=root/'supplement.py'
exec(compile(supp.read_bytes(),str(supp),'exec'),namespace)
archive=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent.parent/'erk-accuracy-geometric-continuum-holdout'/'tableaux.json.gz'
print(json.dumps(namespace['main'](archive),sort_keys=True,separators=(',',':')))
