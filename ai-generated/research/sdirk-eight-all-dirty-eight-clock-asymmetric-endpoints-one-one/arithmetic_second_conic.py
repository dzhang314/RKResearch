#!/usr/bin/env python3
"""The two normalized second defects are opposite, in a complete conic chart."""
from arithmetic_fast import setup,deg,strip
from check_other_star_rank import certificate,proved
from rear_star_rankloss import C2,res,hd,fast_kernel,C
from itertools import combinations
from pathlib import Path
from os import environ
from sys import argv

H,W=C2.gens();D=1+W*W;U=3-W*W;V=D+4*W
def chart(A,mult):
    B={}
    for (i,j,k),v in A.to_dict().items():B.setdefault(j+k,{})[i,j,k]=v
    n=max(B)
    r=C2.constant(0)
    for ij,T0 in B.items():
        r+=C.from_dict(T0).compose(H,H*D-mult*V,U,ctx=C2)*D**(n-ij)
    return r

def proof(phase,backend):
    E,raw,F=setup(phase,True,False,True)
    mult=int(phase[-1])-1
    # The conic base chart omitted by t=(v-1)/(u+1).
    at=lambda p:p.compose(H,H-mult,C2.constant(-1),ctx=C2)
    gg=[at(p) for p in raw+(F,)]
    if all(gg):
        rows=[strip(r,gg) for k,p in E if (r:=at(p))]
        h=hd(rows[0])
        for p in rows[1:]:h=h.gcd(hd(p))
        assert not h.degree()
        print('exceptional u=-1,v=1',phase,'exact h-gcd one',flush=True)
    else:
        print('exceptional u=-1,v=1',phase,'identically zero true guard',gg.index(next(x for x in gg if not x)),flush=True)
    guard=[chart(q,mult) for q in raw+(F,)]+[D,U-D,U-2*D]
    assert all(guard)
    Q=[(k,strip(r,guard)) for k,q in E if (r:=chart(q,mult))]
    print('opposite second residuals conic',phase,[(k,deg(p)) for k,p in Q],flush=True)
    P=dict(Q);gh=[g for g in guard if not deg(g)[1]]
    tags=[('G',j) for j in ('012','Z','01','P','123','03') if j in P]
    tags+=list(combinations(P,2));done=set();h=None
    for i,j in tags:
        if frozenset((i,j)) in done:continue
        done.add(frozenset((i,j)))
        A,B=P[i],P[j]
        if deg(A.gcd(B))[1]>0:continue
        if R:=res(A,B,backend):
            rr=hd(strip(R,gh));h=rr if h is None else h.gcd(rr)
            print(' conic h projection',i,j,rr.degree(),h.degree(),flush=True)
            if h.degree()<=100:break
    assert h is not None and h.degree()==0
    fs=h.factor()[1]
    print(' conic h support',h.degree(),[(f.degree(),j) for f,j in fs],flush=True)
    for f,k in fs:
        ans=certificate(f,list(P.values()),guard)
        print(' h factor',f.degree(),k,ans,flush=True)
        assert ans[0] in proved

if __name__=='__main__':
    lib=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(lib) if lib.exists() else None
    for phase in argv[1:] or ('A2','A3'):proof(phase,backend)
