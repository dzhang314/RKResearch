from pathlib import Path
import sys,hashlib
D=Path(__file__).resolve().parents[1]
def pin(name,digest):
    d=D/name; bb=(d/'SHA256SUMS').read_bytes();assert hashlib.sha256(bb).hexdigest()==digest
    for ln in bb.decode().splitlines():
        hh,sub=ln.split();assert hashlib.sha256((d/sub).read_bytes()).hexdigest()==hh
    return d
front=pin('dirk14-five-rough-genuine-inlet-at-spectral-cut-center','a7b7d0df96944024e4a6fd4223416f114dad80713deb021050a073a808a81a18')
tail=pin('dirk14-two-hidden-causal-moment-real-order-thirteen','6fc8d7d034041bac70a2cedbafd60984e9516276bf81e08e0842e8b69b8872d6')
sys.path.insert(0,str(front))
