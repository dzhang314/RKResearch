#!/usr/bin/env python3
"""Exact raw-unit roles of the shared four-passive-read supplier."""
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
         if isinstance(n, ast.FunctionDef) and n.name == "_dirk14_four_passive_reads")
fragment = ast.get_source_segment(source, node)
old = "for tau in (x for x in proper if x not in R):"
assert fragment.count(old) == 1
env = {"_dirk14_external_shared": lambda: run_path(str(helper)), "prod": prod}
exec(compile(fragment.replace(old, "for tau in (1,):"), str(path), "exec"), env)
for p, S, late_legacy, exact in (
    (1237,[184,435,507,731,803,1054],[421,1077,288,651],[1077,713,58,308,1115]),
    (100279,[26138,39768,49844,50436,60512,74142],
     [46488,51856,86282,39043],[51856,19407,57096,88296,39039]),
):
    late, unit = env[node.name](p, S)
    assert late == (60, late_legacy)
    assert unit == (60, exact)
    print("four passive reads, reflected-unit raw:", p, *unit)
