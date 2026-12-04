from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-positive-cut-rule-all-first-measured-positions'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='cb0940eeadc133b267a207881194bb72bedb17a182592b52f1bbd5c29c0e7291'
for ln in (p/'SHA256SUMS').read_text().splitlines():
 dg,f=ln.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p))
from priorprefix import *
from priorrule import mod as rulemod
jac=rulemod.jac
