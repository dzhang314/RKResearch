"""Literal causal high frequencies against the exact public control."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys

R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-three-live-common-z"
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="9d3ed661bfd5bc30919aa785b324cfe0f045e49b362d2da6ac4fcb28a80b9456"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from arm import add, card, dot, I, mul, nodal, prim, scale, val
from tableau import build, nz, O, Z, zr

A,b,g=build()
_,_,old,_,_,LP,raw,lam,_,_,_,_=g
K5=nodal(old[:5])
h,e,z,w=old[-4:]
rr=old[-4:]
T=[O-c for c in raw]
Cs=[card(old,j) for j in range(5,9)]

def tf(P,j):
    return I([Z]*j+mul([O,-O],P),O,O)
def val_array(P,n):
    return P+[Z]*(n-len(P))
def equal(P,Q):
    n=max(len(P),len(Q))
    for f,g in zip(val_array(P,n),val_array(Q,n),strict=True):
        zr(f-g)
def L(F):
    return [sum(LP[j+2][i]*val(F,rr[j]) for j in range(4)) for i in range(9)]
def using_taps(F):
    G=prim(F,O)
    for i in range(4):
        # These entries are the actual old coefficients after the initial 11,
        # not a raw actuator or an interpolation-derived tap parameter.
        u=sum(A[11+i][11+j]*val(F,rr[j]) for j in range(i))
        G=add(G,scale(Cs[i],-u))
    return G

R0=mul(K5,[-h,O])
P0=mul(R0,[-e,O])
Q0=mul(P0,[-z,O])
for f in (K5,R0,P0):
    equal(L(f),using_taps(f))
equal(L(P0),add(prim(P0,O),scale(Cs[3],-A[14][13]*val(P0,z))))
equal(L(R0),add(add(prim(R0,O),scale(Cs[2],-A[13][12]*val(R0,e))),
    scale(Cs[3],-(A[14][12]*val(R0,e)+A[14][13]*val(R0,z)))))
equal(add(Cs[3],scale(Q0,-Cs[3][8])),[Z]*9)
equal(add(Cs[2],scale(Q0,-Cs[2][8])),scale(P0,(z-w)*Cs[2][8]))
equal(add(Cs[1],scale(Q0,-Cs[1][8])),scale(mul(R0,[-z,O]),(e-w)*Cs[1][8]))
print("all three actual old high frequencies and adjusted e,z,w cardinals from strict old-row entries")
for F in (K5,R0,P0,Q0,*Cs):
    Vf=[I(mul(card(raw,i),F),O,O)/lam[i] for i in range(4)]
    for j in range(3):
        zr(tf(F,j)-sum(lam[i]*T[i]*raw[i]**j*Vf[i] for i in range(3)))
for j in range(3):
    for f in (K5,R0,P0,Q0):
        p=[tf(f,k) for k in range(j+2)]
        zr(tf(prim(f,O),j)-(sum(p[:j+1])-(j+1)*p[j+1])/((j+1)*(j+2)))
U=[lam[i]*T[i] for i in range(3)]
nz(U[0]*U[1]*U[2]*(raw[1]-raw[0])*(raw[2]-raw[0])*(raw[2]-raw[1]))
print("24 original actuator-to-moment bridges, 12 Fubini reads and guarded signed physical rank three")
