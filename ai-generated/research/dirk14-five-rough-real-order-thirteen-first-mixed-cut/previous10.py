from pathlib import Path
import hashlib,sys
base=Path(__file__).resolve().parents[1]
previous=base/'dirk14-five-rough-spectral-inlet-six-terminal-cuts-real-order-thirteen'
dig=hashlib.sha256
m=(previous/'SHA256SUMS').read_bytes();assert dig(m).hexdigest()=='d933120ad840b62105114bacb4c958d31e4340f4598def421ac61d54e001e363'
for ln in m.decode().splitlines():
    dg,f=ln.split();assert dig((previous/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(previous))
from fivebridge13 import *
