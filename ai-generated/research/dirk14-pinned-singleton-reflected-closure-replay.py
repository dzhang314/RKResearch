#!/usr/bin/env python3
"""Pinned reflected singleton role adapter; no legacy modes run."""
from ast import FunctionDef, get_source_segment, parse
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv

assert __debug__ and len(argv) == 2
base = Path(argv[1])
def read(name, digest):
    p = base / name
    b = p.read_bytes()
    assert sha256(b).hexdigest() == digest, name
    return p, b.decode()

external, _ = read("dirk14-external-clock-replay.py",
    "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d")
_, first = read("dirk14-six-proper-current-repeat-replay.py",
    "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567")
_, second = read("dirk14-single-support-fourth-refund-replay.py",
    "1673fc97470c2de3cbd7ddffa54d8a1cc3f35b887a06d3352fc7532730818c7e")
provider = run_path(str(external))
env = {"prod": prod, "combinations": combinations, "provider": provider}
tree = parse(first)
for name in ("_one_active_simplex_rank", "_one_active_fifth_refunds"):
    f, = (n for n in tree.body if isinstance(n, FunctionDef) and n.name == name)
    exec(get_source_segment(first, f), env)
p, S = 100279, [26138,39768,49844,50436,60512,74142]
out = env["_one_active_fifth_refunds"](p, [1,*S], provider["helpers"](p,S),
                  provider["binary_ops"](p), provider["binary_resultant"])
assert out == [(35,[1355,53776,83190]), (210,[32148,23832,63073]),
               (1680,[4122,67715,17489])]
print("reflected singleton fifth-only, first refunds:",p,out)

lo = 'inv, hull, _, card, J, *_ = provider["helpers"](p,S)'
hi = "assert (counts,products,guards)"
set_old = "combinations([0,*[x for x in S if x not in R]],2)"
assert all(second.count(k)==1 for k in (lo,hi,set_old))
fragment = second[second.index(lo):second.index(hi)]
fragment = fragment.replace(lo,lo+"\nS=[1,*S]").replace(
    set_old,"combinations([x for x in S if x not in R],2)")
env.update(p=100931, S=[19534,20887,49996,50936,80045,81398])
exec(compile(fragment,"<reflected fixed two-exception roles>","exec"),env)
out = env["counts"], env["products"], env["guards"]
assert out == ([630,5040,10080],[27415,61782,64376],[57641,59343,95305,27049])
print("reflected singleton fifth-only, two exceptional clocks:",env["p"],*out)
