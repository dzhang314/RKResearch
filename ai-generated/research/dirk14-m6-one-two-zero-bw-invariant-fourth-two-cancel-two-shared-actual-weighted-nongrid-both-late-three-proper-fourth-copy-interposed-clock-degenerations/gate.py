#!/usr/bin/env python3
"""Scout the exact leading and fixed-z collision rate fibres of the local R."""
from pathlib import Path
from sys import argv
from hashlib import sha256
from math import prod
from json import loads
from os import environ,pathsep
h=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(h.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (h/'PINNED.tsv').read_text().splitlines()[1:])
n,dd=next((n,dd) for n,dd in pins.items() if n.endswith('-fourth-copy-interposed-paid-quartic-finite-locus'))
parent=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
            sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==dd)

gate=parent/'gate.py'
src=gate.read_text().split('\nfor p in (202751,202987):')[0]
src=src.replace('here=Path(__file__).resolve().parent','here=Path('+repr(str(parent))+')').replace(
'''    out=tuple(g.norm() for g in gg)
    if not all(out):raise Singular
    return out''','''    return gg''')
exec(compile(src,str(gate),'exec'))
if not direct:
    from flint import fmpz_mod_poly_ctx

def base(p,poly):
    assert poly[-1]==1
    if direct:
        L.RR.init(L.E,p,poly)
        return L.RR.B,L.RR.B((0,1))
    C0=fmpz_mod_poly_ctx(p); P=C0(list(poly));u=C0.gen()
    class B:
        def __init__(a,x=0):
            a.a=x.a if isinstance(x,B) else C0([x]) if isinstance(x,int) else x%P
        def __add__(a,b):
            if isinstance(b,K1):return NotImplemented
            return B(a.a+B(b).a)
        __radd__=__add__
        def __sub__(a,b):
            if isinstance(b,K1):return NotImplemented
            return B(a.a-B(b).a)
        def __rsub__(a,b):return B(b)-a
        def __neg__(a):return B(-a.a)
        def __eq__(a,b):
            if isinstance(b,K1):return NotImplemented
            return a.a==B(b).a
        def __bool__(a):return not a.a.is_zero()
        def __mul__(a,b):
            if isinstance(b,K1):return NotImplemented
            return B(a.a*B(b).a)
        __rmul__=__mul__
        def __truediv__(a,b):return a*B(b).inverse()
        def __rtruediv__(a,b):return B(b)*a.inverse()
        def inverse(a):
            if a.norm()==0:raise Singular
            return B(a.a.inverse_mod(P))
        def __pow__(a,n):return B(a.a.pow_mod(n,P))
        def norm(a):return int(P.resultant(a.a))
    return B,B(u)

K1=type('before_tower',(),{})
def tower(KB,f0,f1):
    class K:
        def __init__(a,v=0):
            if isinstance(v,K):a.a=v.a
            elif isinstance(v,tuple):a.a=tuple(map(KB,v))
            else:a.a=(KB(v),KB(0))
        def __eq__(a,b):
            if isinstance(b,Poly):return NotImplemented
            return a.a==K(b).a
        def __bool__(a):return any(a.a)
        def __neg__(a):return K(tuple(-r for r in a.a))
        def __add__(a,b):
            if isinstance(b,Poly):return NotImplemented
            return K(tuple(x+y for x,y in zip(a.a,K(b).a)))
        __radd__=__add__
        def __sub__(a,b):
            if isinstance(b,Poly):return NotImplemented
            return a+-K(b)
        def __rsub__(a,b):return K(b)+-a
        def __mul__(a,b):
            if isinstance(b,Poly):return NotImplemented
            x,y=a.a; z,w=K(b).a
            return K((x*z-y*w*f0,x*w+y*z-y*w*f1))
        __rmul__=__mul__
        def __pow__(a,k):
            assert k>=0
            r=K(1)
            while k:
                if k&1:r=r*a
                k//=2
                if k:a=a*a
            return r
        def bn(a):
            x,y=a.a
            return x*x-x*y*f1+y*y*f0
        def inverse(a):
            if not a:raise Singular
            x,y=a.a; w=a.bn().inverse()
            return K(((x-y*f1)*w,-y*w))
        def __truediv__(a,b):return a*K(b).inverse()
        def __rtruediv__(a,b):return K(b)*a.inverse()
        def norm(a):
            d=a.bn()
            return d.norm() if d!=KB(0) else 0
    class Poly:
        def __init__(self,t=0):
            if isinstance(t,Poly):self.a=t.a;return
            if isinstance(t,(int,K)):t=(t,)
            arr=[K(z) for z in t]
            while arr and not arr[-1]:arr.pop()
            self.a=tuple(arr)
        def degree(a):return len(a.a)-1
        def __getitem__(a,i):return a.a[i] if i<len(a.a) else K(0)
        def __neg__(a):return Poly(-t for t in a.a)
        def __add__(a,b):
            b=Poly(b)
            return Poly(a[i]+b[i] for i in range(max(len(a.a),len(b.a))))
        __radd__=__add__
        def __sub__(a,b):return a+-Poly(b)
        def __rsub__(a,b):return Poly(b)+-a
        def __mul__(a,b):
            b=Poly(b)
            if not a.a or not b.a:return Poly()
            s=[K(0)]*(len(a.a)+len(b.a)-1)
            for i,x in enumerate(a.a):
                for j,y in enumerate(b.a):s[i+j]+=x*y
            return Poly(s)
        __rmul__=__mul__
        def __call__(a,x):return L.at(a.a,x)
    return K,Poly,K((0,1))
def co_b(K,b,c,U,s,axis,k):
    j=3 if s=='F' else 4
    p=K(0)
    for (i,h,uu,v,z),n,d in C[s]:
        powers=(i,h,uu,v,z)
        if powers[axis]!=k:continue
        p+=K(n)/d*b**i*c**h*U**(uu*(axis!=2))
    return p
def ratepoly(p,b,c,mode):
    rows=[[0]*4 for _ in range(3)]
    for (i,j,u,v,z),n,d in C['R']:
        rows[z][u]=(rows[z][u]+n*pow(d,-1,p)*pow(b,i,p)*pow(c,j,p))%p
    if mode=='D':
        arr=tuple(sum(rows[1][i]*rows[1][k-i]-4*rows[2][i]*rows[0][k-i]
                      for i in range(4) if 0<=k-i<4)%p for k in range(7));want=6
    elif mode=='L':
        arr=tuple(rows[2]);want=3
    else:
        t={'1':1,'b':b,'c':c}[mode]
        a=tuple(sum(rows[z][u]*t**z for z in range(3))%p for u in range(4))
        if mode=='b':
            assert a[0]==0
            arr=a[1:];want=2
        elif mode=='1':
            assert a[3]==0
            arr=a[:3];want=2
        else:
            den=-6*(c-1)*(c-2)%p; lc=b*(2*b-c)*(b-c)%p
            q2=a[3]*pow(den,-1,p)%p
            q1=(a[2]-lc*q2)*pow(den,-1,p)%p
            q0=(a[1]-lc*q1)*pow(den,-1,p)%p
            assert q0*lc%p==a[0]
            arr=(q0,q1,q2);want=2
    assert len(arr)==want+1 and arr[-1],(mode,b,c,arr)
    return tuple(x*pow(arr[-1],-1,p)%p for x in arr),arr[-1]
def vals(K,B,c,U,s):
    return tuple(co_b(K,B,c,U,s,3 if s=='F' else 4,k) for k in range(3))
for p in (202751,202987):
    ns=L.prime_nodes(p); ns0=tuple(ns)
    for mode in ('L','1','b','c','D'):
        ccnt=0; out=[1]*10
        for a,b,c in permutations(ns0,3):
            b,c=b*pow(a,-1,p)%p,c*pow(a,-1,p)%p
            poly,leading=ratepoly(p,b,c,mode)
            KB,U=base(p,poly)
            try:
                fp=vals(KB,KB(b),KB(c),U,'F')
                r0,r1,r2=vals(KB,KB(b),KB(c),U,'R')
                if mode=='D':
                    assert r1*r1-4*r2*r0==KB(0)
                    z=-r1/(2*r2);zz0=r2
                elif mode=='L':
                    assert r2==KB(0)
                    z=-r0/r1; zz0=r1
                else:
                    fake={'1':1,'b':b,'c':c}[mode]
                    assert r0+r1*fake+r2*fake**2==KB(0)
                    z=-r1/r2-fake; zz0=r2
                K,R,V=tower(KB,fp[0]/fp[2],fp[1]/fp[2])
                K1=K
                bb,cc,uu,zz=map(K,(b,c,U,z))
                allout=pp(K,R,bb,cc,uu,V,zz)
                o=tuple(x.norm()%p for x in allout[:-2])
                v=allout[-2].norm()%p
                assert v  # Only the genuine padded Q, B determinant is used.
                g=(leading,fp[2].norm()%p,zz0.norm()%p,*o,v)
                assert len(g)==len(out) and all(g)
                out=[w*h%p for w,h in zip(out,g)]
                ccnt+=len(poly)-1
            except (Singular,AssertionError,ZeroDivisionError) as e:
                print('FAIL',p,mode,a,b,c,poly,type(e).__name__,e,flush=True)
                raise
        assert ccnt==120*(6 if mode=='D' else 3 if mode=='L' else 2) and all(out)
        print(p,mode,ccnt,'complete rate degrees, two V degrees per place; lead, pivot and paid (2,3) norms:',*out,flush=True)

