"""Rebuild from a Mathlib cache with no prebuilt RK objects."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--lean",required=True,type=Path)
p.add_argument("--mathlib-path",required=True)
p.add_argument("--output",required=True,type=Path)
a=p.parse_args()
S=Path(__file__).resolve().parent;O=a.output.resolve()
for line in (S/"SHA256SUMS").read_text().splitlines():
 h,n=line.split(maxsplit=1);assert sha256((S/n).read_bytes()).hexdigest()==h,n
assert not O.exists()
(O/"RKCert/ReviewedNative").mkdir(parents=True)
rows=[line.split()for line in (S/"COMPILE-ORDER").read_text().splitlines()]
env=dict(os.environ,LEAN_BIN=str(a.lean.resolve()),LIBS=a.mathlib_path)
subprocess.run([sys.executable,"-B",str(S/"run-pins.py"),"--output",str(O),
  *[str(S/n)+":"+h for h,n in rows]],env=env,check=True)
for h,n in rows:
 t=Path(n).stem
 if t.endswith("Audit"):
  assert (O/(t+"-"+h[:8]+".log")).read_bytes()==(S/"records"/(t+".txt")).read_bytes()
print("PASS: two fresh Lean modules and the byte-identical three-declaration axiom audit")
