from pathlib import Path
import hashlib,sys,importlib.util
p=Path(__file__).resolve().parents[1]/'dirk14-pure-quadratic-four-consecutive-rough-inlet-exclusion'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='090b54e855d3bf0ccf0139af4c480a3786804885f10b6a88022e4c9d08e05cbe'
for line in (p/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((p/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(p))
sp=importlib.util.spec_from_file_location('four_rough',p/'replay.py');old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
from upstream import *
appl,keys,mono,equal=old.appl,old.keys,old.mono,old.equal
