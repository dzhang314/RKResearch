#!/usr/bin/env python3
"""Exact rank-loss front arithmetic / other D visible in a true rear star."""
from rear_star_centered import centered
from arithmetic_fast import *
from other_star_projection import C2,res,fast_kernel,hd
from check_other_star_rank import certificate,prim,modulo,proved
from math import comb
from pathlib import Path
from os import environ
from itertools import combinations

H,U=C2.gens()
def toHU(P):
    T=P.to_dict();assert not any(j for i,j,k in T)
    return C2.from_dict({(i,k):z for (i,j,k),z in T.items()})
def to_z_rows(P):
    rows=[{} for _ in range(deg(P)[1]+1)]
    for (i,j,k),z in P.to_dict().items():rows[j][i,k]=z
    coeffs=list(map(C2.from_dict,rows));hc=H-1;n=len(coeffs)
    return [sum((comb(j,k)*coeffs[j]*hc**(j-k) for j in range(k,n)),C2.constant(0)) for k in range(n)]
def reduce_z(P,A,B):
    F=to_z_rows(P);n=(len(F)-1)//2;aa=[A**k for k in range(n+1)];bb=[B**k for k in range(n+1)]
    parts=[sum((F[j]*aa[j//2]*bb[n-j//2] for j in range(z,len(F),2)),C2.constant(0)) for z in (0,1)]
    den=bb[n]
    return parts,den
def projection(E,gu,kernel,limit=None):
    H=None
    for i,R0 in enumerate(E):
        for j,R1 in enumerate(E):
            if not j>i:continue
            if deg(R0.gcd(R1))[1]>0:continue
            P0=res(R0,R1,kernel)
            if not P0:continue
            p=hd(strip(P0,gu));H=p if H is None else H.gcd(p)
            print(' projection h',i,j,p.degree(),H.degree(),flush=True)
            if limit is not None and H.degree()<=limit:return H
    assert H is not None
    return H

def prepare():
    Delta,adj,*_=centered()
    E,R,F=setup('S',True,False,True)
    guards=[toHU(r) for r in R if deg(r)[1]==0]
    D=strip(toHU(Delta.n),guards)
    A0,A1=[strip(toHU(z.n),guards) for z in adj[0]]
    assert deg(D)[1]>0
    dguards=tuple(g for g in guards if not deg(g)[1])
    assert all(strip(toHU(x.d),guards).is_constant() for x in (Delta,*[x for r in adj for x in r]))
    return Delta,adj,E,guards,D,A0,A1,dguards

if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.exists() else None
    Delta,adj,E,gu,D,A0,A1,dgu=prepare()
    print('pure rear star rank loss: projected degree',deg(D),flush=True)
    Hr=projection([D,A0,A1],dgu,backend)
    print('adj low-leading loss h factors',Hr.degree(),[(f.degree(),k) for f,k in Hr.factor()[1]],flush=True)
    for f,k in Hr.factor()[1]:
        print(' h factor',f.degree(),certificate(f,[D,A0,A1],gu),flush=True)
    sq=-adj[0][0]/adj[0][1]
    A,B=toHU(sq.n),toHU(sq.d)
    guards=gu+[A1,A,B,A-B,A-2*B]
    gs=[g for g in guards if not deg(g)[1]]
    print('regular square',deg(A),deg(B),flush=True)
    F=[];rows=[]
    for k,P in E:
        if k not in ('G','01','02','12','03','13','23'):continue
        (x,y),_=reduce_z(P,A,B)
        v=B*x*x-A*y*y
        if v and (v:=strip(v,guards)).gcd(D).is_constant():
            F.append((k,v))
        rows.append((k,x,y))
        print(' d norm',k,deg(v) if v else 'zero',flush=True)
    for (i,x,y),(j,X,Y) in combinations(rows,2):
        if not i=='G':break
        if W:=x*Y-y*X:
            W=strip(W,guards)
            if W.gcd(D).is_constant():F.append((i+'-'+j,W))
    acc=None
    for k,v in sorted(F,key=lambda T:deg(T[1])[0]*deg(D)[1]+deg(T[1])[1]*deg(D)[0]):
        r=res(D,v,backend);assert r
        p=hd(strip(r,gs));acc=p if acc is None else acc.gcd(p)
        print('regular h',k,p.degree(),acc.degree(),flush=True)
        if acc.degree()<=70:break
    assert acc is not None
    print('regular h factors',[(f.degree(),k) for f,k in acc.factor()[1]],flush=True)
