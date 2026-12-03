"""Replay the exact immutable fourth-mark parent in the requested coefficient backend."""
from hashlib import sha256
from pathlib import Path
import contextlib,io,os,runpy,sys
HERE=Path(__file__).resolve().parent
PACKET="dirk14-m6-two-two-live-bw-twelve-head-formal-pole-fourth-mark-finite"
def load(mode):
    T=dict(l.split('\t') for l in (HERE/'PINNED.tsv').read_text().splitlines()[1:])
    roots=os.environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(os.pathsep)
    src=next(Path(r)/PACKET for r in roots if (Path(r)/PACKET/'SHA256SUMS').is_file()
        and sha256((Path(r)/PACKET/'SHA256SUMS').read_bytes()).hexdigest()==T[PACKET])
    save=sys.argv[:]
    sys.argv=[str(src/'gate.py'),mode]
    sys.path.insert(0,str(src))
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            return runpy.run_path(str(src/'gate.py'))
    finally:
        sys.argv=save; sys.path.pop(0)

def residual(D,a,at):
    O=D["out"]
    return [at([p[j] if j<len(p) else 0 for p in O],a)
                 for j in range(max(map(len,O)))]

def scales(D,a,x,at,B,C,zero):
    fi=[at(D["D"][i+1:],a) for i in range(6)]
    o=[zero for _ in range(7)]
    for i in range(6):
        o[i]=o[i]+a*fi[i]*at(C[i],x)
        o[i+1]=o[i+1]+fi[i]*at(B[i],x)
    return o
