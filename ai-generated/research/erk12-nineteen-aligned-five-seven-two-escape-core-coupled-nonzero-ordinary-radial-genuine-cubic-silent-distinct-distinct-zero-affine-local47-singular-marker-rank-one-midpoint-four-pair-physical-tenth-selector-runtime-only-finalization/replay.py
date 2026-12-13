"""Append-only runtime wrapper for the identical pinned physical-tenth test."""
import gc
from hashlib import sha256
import os
from pathlib import Path
import sys

OLD = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-midpoint-four-pair-physical-tenth-selector"
MANIFEST = "57a8ae60cf8fb9095c3c67d60d0cba99252a70fb9612981fa34cc3cd99e1f2a4"
REPLAY = "574693704c3fa328ba0ebaa6c4c57183af8af371153f372b12c528a5035e0c44"

def checked(p,digest):
    b = p.read_bytes()
    assert sha256(b).hexdigest() == digest, p
    return b

def add_once(s,anchor,extension):
    assert s.count(anchor) == 1
    return s.replace(anchor,anchor+extension,1)

if __name__ == "__main__":
    assert __debug__ and len(sys.argv) <= 2
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    parent = base/OLD
    checked(parent/"SHA256SUMS",MANIFEST)
    source_path = parent/"replay.py"
    src = checked(source_path,REPLAY).decode("ascii")
    tail = '\nif __name__ == "__main__":\n    main()\n'
    assert src.endswith(tail) and src.count(tail) == 1
    src = src[:-len(tail)]
    src = add_once(src,"    assert back == G\n",
                   "    _KEEPALIVE.append((h,K,R,G,fac))\n")
    src = add_once(src,
                   '        env = {"RF":RF,"t0":R([a]),"r0":R([K(0),K(1)]),"pay":pay}\n',
                   "        _KEEPALIVE.append((g,env))\n")
    assert src.rstrip().endswith(
        'say("EMPTY all four midpoint residue pairs by original physical tenth")')
    src += "    return excluded, remaining\n"
    # No scientific branch, arithmetic, guard, or output was changed above.
    # Keep the native contexts and their exec environments live until process exit.
    gc.disable()
    keep = []
    env = {"__name__":"pinned_original_physical_tenth","__file__":str(source_path),
           "_KEEPALIVE":keep}
    exec(compile(src,str(source_path)+":lifetime-only","exec"),env)
    result = env["main"]()
    assert type(result) is tuple and len(result) == 2
    assert all(type(x) is int and 0 <= x <= 4 for x in result) and sum(result) == 4
    assert keep
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
