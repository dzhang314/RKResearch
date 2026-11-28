#!/usr/bin/env python3
"""Produce the integer rescaled tower input consumed by verify-q3.cpp."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import json,sys
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
name=Path(__file__).with_name("verify-q3.py")
spec=spec_from_file_location("integral",name)
q=module_from_spec(spec);spec.loader.exec_module(q)
data=json.loads(Path(sys.argv[1]).read_text())
rel,D,A,b,c,bush=q.integralize(data)
print(D)
print(*rel[0])
for row in rel[1]+rel[2]:print(*row)
for row in A:
    for x in row:print(*x)
for x in b+c:print(*x)
print(*q.integral(v*D**11 for v in bush))
