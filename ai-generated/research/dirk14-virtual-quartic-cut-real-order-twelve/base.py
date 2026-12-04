from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-thirteen-row-virtual-quartic-adjoint-cut'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='37d814a27ce28c70db8fad25d993889523e0e470e5f9166a356de47043059e90'
for ln in (p/'SHA256SUMS').read_text().splitlines():
    dg,f=ln.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p))
from linkfront import *
