#!/usr/bin/env python3
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
P=Path(__file__).resolve().parents[1]/"dirk14-raw-helper-one-pair-after-return-scalar-eight"
m=P/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="139df44cfe0f8d216bff563f5aa88406aa7eea48ebb6491e99cbed0bdc7a03b1"
for v in m.read_text().splitlines():
    h,f=v.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==h
spec=spec_from_file_location("positive_actual_scalar",P/"scalar.py")
F=module_from_spec(spec);spec.loader.exec_module(F)
B=F.actual()
print("Actual three nonanchor unused scalar cardinals vs the common paid one:",
      *[F.sn(B["C"][j]-B["C"][1])for j in [9,10,11]])
