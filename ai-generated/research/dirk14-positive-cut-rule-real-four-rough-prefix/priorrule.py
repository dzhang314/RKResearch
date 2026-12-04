import sys,hashlib,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[1]/'dirk14-two-hidden-positive-scalar-cut-rule'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='ac47bbbd90d5f718d0c2e8bab5a4ef61f2a4ceae9e54aaf30a58e78d67225c67'
for ln in (p/'SHA256SUMS').read_text().splitlines():
 dg,f=ln.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p));spec=importlib.util.spec_from_file_location('pinned_scalar_rule',p/'certificate.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
from priorcuts import *
one=mod.one
