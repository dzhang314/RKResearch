#!/usr/bin/env python3
"""Exact zero-clock roles of the shared four-passive-read supplier."""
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
exec(compile(fragment.replace(old, "for tau in (0,):"), str(path), "exec"), env)
p, S = 100279, [26138,39768,49844,50436,60512,74142]
old_late, zero = env[node.name](p, S)
assert old_late == (60, [46488,51856,86282,39043])
assert zero == (60, [51856,19407,28638,89111,67743])
print("four passive reads, numerical-zero raw:", p, *zero)
