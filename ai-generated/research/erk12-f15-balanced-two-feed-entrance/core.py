"""Balanced second live raw feed: exact scalar construction from the original F11 plane."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from os import environ
from flint import arb,ctx,fmpq_mat
import sys
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
SRC=R/"erk12-f13-true-jacobi-delayed-ten"
m=(SRC/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="c71628961103785fbd1bc281edb4a7903f47f3f04eabe6b34ec6a827a1ebb5bd"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((SRC/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(SRC))
from bound import read as original_read,ar,Z,O,rat,lift
from formula import val,I,mul,nodal,dot,formula
from physical import read_open,rank,extend,update,pad
sys.path.pop(0)
ctx.prec=1000

def read():
    """Independently tighten the pinned original common real root."""
    import json
    q=json.loads((SRC/"root.json").read_text())
    p=list(map(rat,q["center"]))
    rad=rat("1e-110")
    X=[arb(v)for v in p];U=[arb(v,rad)for v in p]
    A=formula(*lift(X),*q["pivots"])
    B=formula(*lift(U),*q["pivots"])
    V=fmpq_mat([[z.mid().fmpq()for z in w.d]for w in A]).inv()
    assert V.det()!=0
    move=max(abs(sum(arb(V[i,j])*A[j].x for j in range(4))).upper()for i in range(4))
    con=max(sum(abs(arb(int(i==l))-sum(arb(V[i,j])*B[j].d[l]for j in range(4))).upper()
                for l in range(4))for i in range(4))
    assert move<ar("1e-145") and con<ar("1e-90") and move<arb(rad)*(1-con)
    old,_=original_read()
    assert all(a.contains(b)for a,b in zip(old,U,strict=True))
    E,G=formula(*U,*q["pivots"],extra=True)
    assert all(0 in z for z in E)
    return U,G

def nz(v):
    assert 0 not in v
    return v

def zr(v):
    v=arb(v)
    assert 0 in v and v.rad()<ar("1e-75"),v

def card(c,j):
    p=nodal(c[:j]+c[j+1:])
    d=nz(val(p,c[j]))
    return [u/d for u in p]

def geom(head,h,e,w):
    R,G=head
    rough=G["old"][1:5]
    K5=nodal([Z]+rough)
    P=mul(K5,nodal([h,e]))
    dw=I(P,w)
    if 0 in dw:return None
    z=I([Z]+P,w)/dw
    n0=[Z]+rough+[h,e,z,w]
    if any(0 in a-b for a,b in combinations(n0+[O],2)):return None
    K9=nodal(n0)
    J=mul(K9,[O,-O])
    m=[I([Z]*i+J,O)for i in range(3)]
    delta=m[1]-m[0]
    E=m[2]-2*m[1]+m[0]
    xi=ar("1/9513504")
    if 0 in delta:return None
    B=2*(xi-E)/(3*delta)
    p0=delta+B*m[0]
    if 0 in p0:return None
    A=B*delta/(2*p0)
    a=O-A;b=O-B
    nod=n0+[a,b,O]
    gap=min(abs(a-b).lower()for a,b in combinations(nod,2))
    if gap<=0:return None
    return gap,nod,(h,e,z,w,a,b,A,B,xi,K9,m,dw,delta,p0)
