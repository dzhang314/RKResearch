from pathlib import Path
from os import environ,pathsep
from sys import argv,path
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
import json

from local import pp,primitives
here=Path(__file__).resolve().parent
wanted=dict(row.split('\t') for row in (here/'PINNED.tsv').read_text().splitlines()[1:])
def plate(suffix):
    k=next(k for k in wanted if k.endswith(suffix))
    for rt in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep):
        d=Path(rt)/k
        if (d/'SHA256SUMS').is_file() and sha256((d/'SHA256SUMS').read_bytes()).hexdigest()==wanted[k]:
            return d
    raise AssertionError(k)
source=plate('-sixth-zero-carrier-exclusion')
path.insert(0,str(source))
import carrier
path.pop(0)
direct=len(argv)>1
with redirect_stdout(StringIO()):
    F,A0=carrier.projection()
F,A0=map(carrier.unpack,(F,A0))
support={len(cs)-1:list(map(int,cs)) for cs,e in json.loads((source/'support.json').read_text()) if len(cs)-1>=4}
assert set(support)=={4,6,14,48,51,59,60,233}
def res(t,x,p):
    xp=[pow(x,k,p) for k in range(max(k for k,j in t)+1)]
    a=[0]*(max(j for k,j in t)+1)
    for (k,j),v in t.items():a[j]=(a[j]+xp[k]*(int(v)%p))%p
    return pp(p,a)
places={48:((47,26,15),(59,4,55)),51:((59,15,26),(67,64,30)),
        59:((37,5,16),(41,35,37)),60:((37,5,16),(59,7,50)),233:((37,15,1),(43,5,35))}
for d,pairs in places.items():
    p,x,w=pairs[direct]
    L=pp(p,support[d]); assert L.degree()==d and L(x)==0 and L.derivative()(x)!=0
    K=res(F,x,p); assert K.degree()==8
    common=K.gcd(res(A0,x,p)); assert common.degree()==1 and common(w)==0
    C1,C2,C3,C0=primitives(p,x,w,direct)
    assert C1.degree()==4
    q=C1.gcd(C2)
    assert q.degree()==int(d==233) and q.gcd(C3).degree()==0
    assert C0.degree()==7
print("Five original exceptional towers: degree-preserving F, unique integral omega residue, full quartic sixth test.")
print("Four quartic/quintic residue pairs are coprime; the degree-233 residue pair is killed by the third paid cross.")
print("The entire earlier carrier resultant vanishing is excluded, independent of its root or the actual sixth.")
print("Guarded diagonal comparison: exact forced origin factor and residual of degree at most seven.")
