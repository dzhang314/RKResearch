#!/usr/bin/env python3
"""Unit-containing triples of the shared rank-one primitive test."""
import ast
from hashlib import sha256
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
         if isinstance(n, ast.FunctionDef) and n.name == "_dirk14_rank_one_three_reads")
fragment = ast.get_source_segment(source, node)
old = "for R in combinations(S,3):"
assert fragment.count(old) == 1
env = {"prod": prod}
exec(compile(fragment.replace(old, "for R in ((*T,1) for T in combinations(S,2)):"), str(path), "exec"), env)
provider = run_path(str(helper))
for p, S, expected in (
    (1237,[184,435,507,731,803,1054],[163,608]),
    (100279,[26138,39768,49844,50436,60512,74142],[64646,86327]),
):
    result = env[node.name](p, S, provider)
    assert result == (15, expected)
    print("rank-one three passive reads, unit:", p, *result)
