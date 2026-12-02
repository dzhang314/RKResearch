#!/usr/bin/env python3
"""Padded degree-16 projector and complete fixed-field unit guards."""
from itertools import permutations
from math import prod
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
name,digest=next((n,h) for n,h in pins.items() if n.endswith("-first-gap-clock"))
old=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
         and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sp=spec_from_file_location("poly_engine",old/"poly_engine.py")
E=module_from_spec(sp)
sp.loader.exec_module(E)
def coeff(t,i): return t[i] if i<len(t) else 0
def plain(t):
    assert not isinstance(t,E.H) or len(t.a)<=1
    return coeff(t.a,0) if isinstance(t,E.H) else int(t)%p
def factor_x(f,a):
    n=len(f)-1
    h=[0]*n
    for i in range(n-1,-1,-1):
        h[i]=(f[i+1]+(a*h[i+1] if i+1<n else 0))%p
    assert E.at(f,a)==0
    assert E.mul(tuple(h),(-a,1))==f
    return tuple(h)
def gcd(f,g):
    while g:f,g=g,E.rem(f,g)
    return E.sc(f,E.inv(f[-1])) if f else ()
def new_R(a,b,c,r):
    def eq(X,Y):
        P,p2,p1,U,V,L1=E.opening(a,b,c,r,X,Y)
        F0=p2*X*Y*V**2-p1*V*L1+U*L1**2
        return P,F0,L1,p2
    if not direct:
        P,F0,L1,p2=eq(E.XX,E.YY)
        assert P.degrees()[1]==2 and tuple(f.degrees()[1] for f in (F0,L1,p2))==(5,2,1)
        out=[]
        for h,n in ((F0,16),(L1,8),(p2,4)):
            g=P.resultant(h,1)
            assert g.degrees()[0]<=n
            data=g.to_dict()
            out.append(E.trim(int(data.get((j,0),0)) for j in range(n+1)))
    else:
        vals=[]
        for x in range(17):
            P,*gs=eq(E.H((x,)),E.H((0,1)))
            vals.append(tuple(E.syl(P.a,v.a,2,n) for v,n in zip(gs,(5,2,1))))
        out=[]
        for i,n in enumerate((16,8,4)):
            v=()
            for val,h in zip(vals,E.interp_weights(n)):
                v=E.add(v,E.sc(h,val[i]))
            assert all(E.at(v,k)==vals[k][i] for k in range(n+1,len(vals)))
            out.append(v)
    assert len(out[0])==17
    return eq,*out
for p in (1237,202751,202987):
    labels=E.set_prime(p,direct)
    data=[]
    for a,b,c,r in permutations(labels,4):
        h=E.div(b**3*(b-2*a)*(c-a),12*(b-c)*(b-E.div(a,2)))
        d=E.div(b**3,6)
        assert h and d and (h-d)%p
        eq,R,RL,RP=new_R(a,b,c,r)
        f=R
        for a0 in (0,0,0,h,d,d,d):f=factor_x(f,a0)
        assert len(f)==10 and all(E.at(f,k) for k in (0,h,d))
        # Guard the leading P_Y^2 degeneration by the true fixed linear fibre.
        vh=eq(E.H((h,)),E.H((0,1)))[0].a
        assert len(vh)==2 and all(vh)
        y0=E.div(-vh[0],vh[1])
        eh=plain(eq(h,y0)[1])
        assert eh
        # Exclude a zero second-variable residue by its only other fixed P(X,0) root.
        pp=[plain(eq(x,0)[0]) for x in (0,1,2)]
        assert not pp[0]
        v=E.div(pp[2]-2*pp[1],2)
        yzero=E.div(v-pp[1],v)
        guard=E.at(f,yzero)
        assert guard
        # A negative Z valuation would make both true leading coefficients zero.
        assert gcd(gcd(f,RL),RP)==(1,)
        # Check the zero Z fibre against both fixed constant parts.
        q=E.row((a,b,c,r),tuple(E.div(r**(k+1),k+1) for k in range(1,5)))
        ee=E.div(a**3,6)
        xx=E.div(-ee*q[0]*(c-a),q[1]*(c-b))
        yy=E.div(ee*q[0]*(b-a),q[2]*(c-b))
        rz=plain(eq(xx,yy)[0])
        assert rz
        data.append((f[-1],E.at(f,0),E.at(f,h),E.at(f,d),eh,guard,rz))
    assert len(data)==360
    print(p,"360 degree-nine projector and fixed unit-guard products",*(prod(row)%p for row in zip(*data)))
