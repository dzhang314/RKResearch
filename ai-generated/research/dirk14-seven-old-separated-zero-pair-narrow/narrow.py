"""Exact new narrower last-clock geometry, with Phi paid before any fit."""
from pathlib import Path
import sys
from fractions import Fraction
from itertools import combinations
from flint import fmpq,fmpq_mat,fmpq_poly,arb,ctx
A=Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-asymmetric'
sys.path.insert(0,str(A))
from asym import PolyOps,data,genuine
ctx.prec=320
q=fmpq
U=fmpq_poly([0,1])
I=lambda u:sum((v/(i+1)for i,v in enumerate(u.coeffs())if i%2==0),q(0))

def six_parameters(K,y,z,free):
    """The last three physically committed proper clocks plus three affine shape controls."""
    Z,O=K.Z,K.O
    ck=K.check
    v=2*y*z*(y+z)/ck(6*y*z-y*y-z*z)
    last=[2*t-O for t in (v,z,y)]
    B=[-O,Z,O]
    T=K.pro([[-t,O]for t in last])
    C=K.mul(B,T)
    p=[K.mom([Z]*n+C)for n in range(9)]
    mat=[[p[i+j]for j in range(3)]for i in range(3)]
    rhs=[-p[i+6]-sum((u*p[i+j+3]for j,u in enumerate(free)),Z)for i in range(3)]
    # Explicit three-step Gaussian elimination in any scalar arithmetic with verified pivots.
    M=[r+[v]for r,v in zip(mat,rhs)]
    for j in range(3):
        k=next(i for i in range(j,3)if K.n(M[i][j]))
        M[j],M[k]=M[k],M[j]
        s=ck(M[j][j]);M[j]=[u/s for u in M[j]]
        for k in range(3):
            if k!=j:
                t=M[k][j]
                M[k]=[u-t*v for u,v in zip(M[k],M[j])]
    P=[r[-1]for r in M]+list(free)+[O]
    return P,K.mul(T,P),last,v

def scalar():
    a,b,c=q(25,81),q(1,49),q(1,9)
    y,z=q(1,3),q(2,3)
    v=2*y*z*(y+z)/(6*y*z-y*y-z*z)
    assert v==q(4,7) and b==(2*v-1)**2
    Y=fmpq_poly([0,1])
    im=lambda u:sum((v/(2*i+1)for i,v in enumerate(u.coeffs())),q(0))
    T=Y*(Y-1)*(Y-a)*(Y-b)*(Y-c)
    d=im(T*Y)/im(T)
    assert q(3,5)<d<1
    Z=U*(U**2-a)*(U**2-b)*(U**2-c)*(U**2-d)
    T=(U+q(1,3))*(U-q(1,3))*(U-q(1,7))
    P,R=divmod(Z,T)
    assert not R and P.degree()==6
    free=P.coeffs()[3:6]
    K=PolyOps(q(0),q(1),bool)
    P0,H,last,v2=six_parameters(K,y,z,free)
    assert v2==v and fmpq_poly(P0)==P and fmpq_poly(H)==Z
    M=[K.mom([q(0)]*j+K.mul([-q(1),q(0),q(1)],T.coeffs()))for j in range(5)]
    E=fmpq_mat([[M[i+j]for j in range(3)]for i in range(3)]).det()
    assert E
    assert all(not I((U**2-1)*Z*U**j)for j in range(3))
    print("Narrow exact tail y,z,v:",y,z,v,"other squared radius",d,"scalar pivot",E,flush=True)
    print("Narrow actual six-hull free coordinates",*[str(x)for x in free],flush=True)
    return a,d,H,(y,z),free

def physical(S):
    a,d,H,_,_=S
    A,B=arb(a).sqrt(),arb(d).sqrt()
    roots=[A,-A,arb(0),B,-B,-arb(q(1,7)),arb(q(1,7)),arb(q(1,3)),-arb(q(1,3))]
    K=PolyOps(arb(0),arb(1),lambda x:x>0 or x<0)
    h=list(map(arb,H))
    u,dd,M,R,ka,Hu=data(K,h,roots)
    l=[arb(-1),arb(1),u,*roots]
    assert all(-1<x<1 for x in l[2:]) and all(K.n(x-y)for x,y in combinations(l,2))
    old=[arb(q(3,5)).sqrt(),-arb(q(3,5)).sqrt(),arb(q(1,5)),arb(q(3,5))]
    assert all(K.n(x-y)for x in l[2:]for y in old)
    r=(1-u)/2
    assert K.n(r*(r-1)*(4*r-3)*(5*r-2)*(5*r-1))
    Pu=[i*a for i,a in enumerate(Hu)if i]
    W=[ka(t)/K.val(Pu,t)for t in [-K.O,K.O]+roots]
    assert all(K.n(w)for w in W)
    assert any(K.n(x)for x in R) and K.n(K.val(R,u)) and K.n(K.val(R,roots[-1]))
    F,m=genuine(K,h,roots)
    print("All actual scalar, restore, first co-site and quadratic-kernel guards pass.",flush=True)
    p=lambda x:x.str(12,radius=False)
    print("First narrow clock/true chronology residue displays",p(u),*map(p,F),flush=True)
    return u,W,R

if __name__=="__main__":
    physical(scalar())
