"""Exact kernel evaluations on the consecutive honest stages; arithmetic from the pinned replay."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from collections import Counter
source=Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-rigid-tail-exclusion"/"check.py"
with redirect_stdout(StringIO()):
    old=run_path(str(source))
for name in ("I","iv","nz","sep","pp","rootquad","interp","shiftcritical","fixed","H","W0","W1","h","moments"):
    globals()[name]=old[name]
def prodpoly(cs,ds):
    out=[iv(0) for i in range(len(cs)+len(ds)-1)]
    for i,a in enumerate(cs):
        for j,b in enumerate(ds):out[i+j]+=a*b
    return out
def integ(asc,e):
    return sum((v*e**(j+1)/(j+1) for j,v in enumerate(asc)),iv(0))
def quadratic(z0,z2,zD,D):
    # Values at 0,2,D.
    b2=((zD-z0)/D-(z2-z0)/2)/(D-2)
    return [z0,(z2-z0)/2-2*b2,b2]
counts=Counter()
for ids in combinations(range(5),2):
    rs=[root for i,root in enumerate(fixed) if i not in ids]
    a,b,c=rs
    rev=[iv(1),-a-b-c,a*b+a*c+b*c,-a*b*c]
    fwd=[iv(-1),3+rev[1],-(3+2*rev[1]+rev[2]),pp(rev,1)]
    reg=shiftcritical(rev,rs,130)
    halves=shiftcritical(fwd,[1-r for r in rs[::-1]],125)
    for ti,t in enumerate(reg):
        one=pp(rev,t); aa=t**3; bb=rev[1]*t*t
        if not rootquad(aa+one,aa+bb-one,-rev[3]):continue
        beta=1-2*t
        for s in halves:
            w3=pp(fwd,s);nz(w3)
            pc=[fwd[0]*s**3/w3,fwd[1]*s*s/w3,fwd[2]*s/w3,fwd[3]/w3]
            P=lambda x:pp(pc,x)
            pA,pB,pC,pD=pc;P2=P(2);D=beta/s
            rr=rootquad(pA+1,pA+pB-1,-pD)
            if not rr:continue
            S,R=rr;sep([iv(0),iv(1),iv(2),D,S,R]);nz(P2);nz(P2+4)
            L=lambda y:interp([iv(1),S,R],[iv(0),h(S),h(R)],y)
            W2=-(4+P2)/(3*P2);u4=4*W2/(P2+4)
            for ff in ids:
                e=(1-fixed[ff])/s;M0,M1,M2=moments(e)
                for k in (8,9):
                    if k==9:
                        X=-pD/(4*pA-3*P2); den=M1-X*M0;nz(den)
                        F=5*M2*(D-X)*(D-2)/(4*den)
                    else:
                        den=M1-D*M0;nz(den)
                        den2=(4*pA-3*P2)*den+15*P2*M2
                        nz(den2)
                        X=(15*P2*M2*D-pD*den)/den2
                        F=iv(0)
                    sep([iv(0),iv(1),iv(2),D,S,R,X])
                    Az=W0(D)-F*H(D);Bz=W1(D)-L(D)+F
                    # L0(D)=-Bz+(Az+Bz*P(D))*j with j=1/(P(D)-v).
                    J0=quadratic(iv(0),u4,-Bz,D)
                    J1=quadratic(iv(0),iv(0),Az+Bz*P(D),D)
                    f=integ(prodpoly(pc[::-1],J0),e)
                    g=integ(prodpoly(pc[::-1],J1),e)
                    hn=[iv(1)]
                    for root in [iv(1),iv(2),S,R,X]:hn=prodpoly(hn,[-root,iv(1)])
                    hD=pp(hn[::-1],D);m0=-hn[0]/pD
                    K0=quadratic(m0,iv(0),iv(0),D);K1=quadratic(iv(0),iv(0),-hD,D)
                    l=integ(hn,e)+integ(prodpoly(pc[::-1],K0),e)
                    m=integ(prodpoly(pc[::-1],K1),e)
                    nz(f);nz(g)
                    j=-f/g
                    ell=[x+j*y for x,y in zip(J0,J1)]
                    mpol=[x+j*y for x,y in zip(K0,K1)]
                    pm=prodpoly(pc[::-1],mpol)
                    hplus=[x+y for x,y in zip(hn,pm)]
                    pell=prodpoly(pc[::-1],ell)
                    ee=(1-fixed[next(i for i in ids if i!=ff)])/s
                    d11=integ(pell,ee)*pp(hplus[::-1],e)-integ(hplus,ee)*pp(pell[::-1],e)
                    nz(d11);counts[k,nz(d11)]+=1
for k in (8,9):
    print("unrestricted early amplitude",k,"two-honest determinant signs:",counts[k,-1],counts[k,1])
