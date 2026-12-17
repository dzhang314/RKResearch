#!/usr/bin/env python3
"""Measured-unit roles of the existing four-passive-read supplier."""
import ast
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv

assert len(argv) == 2, "pass tracked dirk14-six-proper-current-repeat-replay.py"
path = Path(argv[1]).resolve()
supplier = path.read_bytes()
assert sha256(supplier).hexdigest() == "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
helper = path.with_name("dirk14-external-clock-replay.py")
assert sha256(helper.read_bytes()).hexdigest() == "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d"
source = supplier.decode()
node, = (n for n in ast.parse(source).body
         if isinstance(n, ast.FunctionDef) and n.name == "_dirk14_four_passive_reads")
fragment = ast.get_source_segment(source,node)
old = "for R in combinations(proper, 4):"
assert fragment.count(old) == 1
provider = run_path(str(helper))
env = {"_dirk14_external_shared":lambda:provider,"prod":prod}
exec(compile(fragment.replace(old,"for R in ((*T,1) for T in combinations(proper,3)):"),str(path),"exec"),env)
p,S = 100279,[26138,39768,49844,50436,60512,74142]
zero,one = env[node.name](p,S)
assert zero == (80,[55743,89887,25746,5441])
assert one == (240,[66074,56774,288,57303,63655])
inv,hull,_,_,J,*_ = provider["helpers"](p,S)
units = []
for R0 in combinations(S,3):
    R = (*R0,1)
    K_R = hull([0,*R])
    raw_clocks = [x for x in S if x not in R]
    den = {x:J(K_R,x) for x in R}
    assert all(den.values())
    for last in R:
        T = tuple(x for x in R if x!=last)
        K_T = hull([0,*T])
        for tau,rho in combinations(raw_clocks,2):
            u = sum((x-tau)*(x-rho)*J(K_T,x)*inv(den[x]*prod(x-y for y in T if y!=x))
                    for x in T) % p
            assert u,(R,last,tau,rho)
            units.append(u)
two = (len(units),prod(units)%p)
assert two == (240,7393)
print("four passive reads, measured unit:",p,zero,one,two)
