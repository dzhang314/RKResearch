from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-changed-positive-cut-rule-eight-real-physical-rows'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='79a17cd9a2caabfc28888f7939658b7b18679b8afa4850e201ee8a21177e3413'
for ln in (p/'SHA256SUMS').read_text().splitlines():
 dg,f=ln.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p))
from eight import *
from predecessor import adj
from twotable import original
