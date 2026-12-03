#!/usr/bin/env python3
"""Exact leading coefficient for the actual lower padded exterior projection."""
from fractions import Fraction
from hashlib import sha256
from itertools import product,permutations
from json import loads
from math import prod,isqrt
from os import environ,pathsep
from pathlib import Path
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
def loc(s):
    n,d=next((n,d) for n,d in pins.items() if n.endswith(s))
    return next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
parent=loc('-fourth-local-norm-with-debit')
tables=loads((parent/'coeffs.json').read_text())
from flint import fmpq,fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('b','c'))
src=loc('-fourth-copy-no-prior-clock-locus')/'formal.py'
tx=src.read_text()
exec(tx[tx.index('class Rat:'):tx.index('def poly_hull')])
K=Rat
b,c=map(K,C.gens())
symbolic=True
def coeff(n,d):
    return K(C.constant(fmpq(n,d))) if symbolic else K(Fraction(n,d))

class Mod:
    def __init__(t,u=0):
        if isinstance(u,Mod):t.v=u.v
        elif isinstance(u,Fraction):t.v=u.numerator*pow(u.denominator,-1,p)%p
        else:t.v=int(u)%p
    def __add__(t,u):return Mod(t.v+Mod(u).v)
    __radd__=__add__
    def __sub__(t,u):return Mod(t.v-Mod(u).v)
    def __rsub__(t,u):return Mod(Mod(u).v-t.v)
    def __neg__(t):return Mod(-t.v)
    def __mul__(t,u):return Mod(t.v*Mod(u).v)
    __rmul__=__mul__
    def __truediv__(t,u):return Mod(t.v*pow(Mod(u).v,-1,p))
    def __rtruediv__(t,u):return Mod(Mod(u).v*pow(t.v,-1,p))
    def __eq__(t,u):return t.v==Mod(u).v
    def __bool__(t):return bool(t.v)
    def __pow__(t,k):return Mod(pow(t.v,k,p))
    def __repr__(t):return str(t.v)

class S:
    def __init__(t,x=0,prec=None):
        if isinstance(x,S):
            assert prec is None
            t.a,t.prec=x.a,x.prec
        else:
            if not isinstance(x,dict): x={0:K(x)}
            t.a={i:x[i] for i in x if (prec is None or i<prec) and x[i]!=K(0)}
            t.prec=prec
    def at(t,i):return t.a.get(i,K(0))
    def ord(t):return min(t.a) if t.a else t.prec
    def __neg__(t):return S({i:-v for i,v in t.a.items()},t.prec)
    def __add__(t,u):
        if isinstance(u,X):return NotImplemented
        u=S(u); lim=merge(t.prec,u.prec)
        return S({i:t.at(i)+u.at(i) for i in t.a.keys()|u.a.keys() if lim is None or i<lim},lim)
    __radd__=__add__
    def __sub__(t,u):
        if isinstance(u,X):return NotImplemented
        return t+-S(u)
    def __rsub__(t,u):return S(u)+-t
    def __mul__(t,u):
        if isinstance(u,X):return NotImplemented
        u=S(u)
        def s(a,b):return a+b if a is not None and b is not None else None
        lim=merge(s(t.prec,u.ord()),s(u.prec,t.ord()))
        out={}
        for i,v in t.a.items():
            for j,w in u.a.items():
                k=i+j
                if lim is None or k<lim:out[k]=out.get(k,K(0))+v*w
        return S(out,lim)
    __rmul__=__mul__
    def __truediv__(t,u):
        u=S(u)
        assert u.prec is None and set(u.a)=={0}
        return t*S(1/u.a[0])
    def __pow__(t,k):
        assert k>=0
        s=S(1)
        for _ in range(k):s=s*t
        return s
    def shift(t,k):
        return S({i+k:v for i,v in t.a.items()},None if t.prec is None else t.prec+k)
    def __repr__(t):return f'S({t.a}, {t.prec})'

def merge(a,b):
    if a is None:return b
    if b is None:return a
    return min(a,b)

class X:
    def __init__(t,x=0):
        if isinstance(x,X):t.a=x.a
        elif isinstance(x,(tuple,list)):t.a=tuple(map(S,x))
        else:t.a=(S(x),)
    def __getitem__(t,i):return t.a[i] if i<len(t.a) else S(0)
    def __add__(t,u):
        u=X(u); return X([t[i]+u[i] for i in range(max(len(t.a),len(u.a)))])
    __radd__=__add__
    def __neg__(t):return X([-v for v in t.a])
    def __sub__(t,u):return t+-X(u)
    def __rsub__(t,u):return X(u)+-t
    def __mul__(t,u):
        u=X(u); res=[S(0)]*(len(t.a)+len(u.a)-1)
        for i,v in enumerate(t.a):
            for j,w in enumerate(u.a):res[i+j]+=v*w
        return X(res)
    __rmul__=__mul__
    def __truediv__(t,a):return X([s/a for s in t.a])
    def __call__(t,s):
        z=S(0)
        for v in reversed(t.a):z=z*s+v
        return z
    def integral(t):return X([S(0)]+[v/(i+1) for i,v in enumerate(t.a)])

def poly_root(which,r,n):
    k=3 if which=='F' else 4; scaled={}
    for powers,num,den in tables[which]:
        i,j,m,v,z=powers
        d=3-m-(v if which=='F' else 0); yy=v if which=='F' else z
        assert d>=0
        a=coeff(num,den)*b**i*c**j
        scaled[d,yy]=scaled.get((d,yy),K(0))+a
    assert sum(v*r**j for (i,j),v in scaled.items() if i==0)==K(0)
    slope=sum(j*v*r**(j-1) for (i,j),v in scaled.items() if i==0 and j>0)
    assert slope!=K(0)
    dct={0:r}
    for k in range(1,n+1):
        ans=S(dct); terms=S(0)
        for (i,j),cc in scaled.items():
            if i<=k:terms+=((ans**j)*S(cc)).shift(i)
        dct[k]=-terms.at(k)/slope
    return S(dct,n+1)

def anchor_card(T,t):
    xx=X((0,1)); h=xx
    for u in T:
        if t!=u:h=h*(xx-u)/(t-u)
    return h/t

def interp(T,vs,at):
    p=0
    for i,(t,v) in enumerate(zip(T,vs)):
        q=v
        for k,u in enumerate(T):
            if i!=k:q=q*(at-u)/(t-u)
        p+=q
    return p

def resultant(F,G,m,n):
    n0=m+n
    am=[F[k] for k in range(m,-1,-1)]
    bm=[G[k] for k in range(n,-1,-1)]
    a=[[S(0)]*i+am+[S(0)]*(n-1-i) for i in range(n)]
    a+=[[S(0)]*i+bm+[S(0)]*(m-1-i) for i in range(m)]
    out=[S(1)]+[S(0)]*((1<<n0)-1)
    for j in range(1,1<<n0):
        cols=[i for i in range(n0) if j>>i&1];r=len(cols)-1
        out[j]=sum((-1)**(r-h)*a[r][i]*out[j^(1<<i)] for h,i in enumerate(cols))
    return out[-1]

def poly(U,V,Z):
    P,B,C=S(1),S(b),S(c);T=(P,B,C);d=(S(1)/6,U,V)
    cards=[anchor_card(T,t) for t in T]
    x=X((0,1))
    Delta=(Z-P)*(Z-B)*(Z-C)
    T2=(B**3/6-U)/(B-P);delta=B/2-T2/B
    HL=lambda s:interp(T[:2],(U/2,U*delta+T2/6),s)
    LL=lambda s:interp(T[:2],(3*U/2,U*(1+B)+B**3*(B-2)/12),s)
    Y=tuple(sum(q[i+1]*f for i,f in enumerate((U*C**2/2,U*(C**3/3+V),U*C**4/4+V*LL(C)))) for q in cards)
    HK=lambda x:interp(T,(U*V/2,V*(U*delta*B+T2/6),sum(t*w*d for t,w,d in zip(T,Y,d))),x)
    LK=lambda x:interp(T,(9*U*V/5,V*(T2+delta*B**4-B**5/5),sum(t**4*w for t,w in zip(T,Y))-U*C**5/5),x)
    GH=lambda t,t0,t1,x: LK(x)-(Z+t0+t1)*V*LL(x)+U*V*(Z*(t0+t1)+t0*t1)
    TT=tuple(tuple(u for j,u in enumerate(T) if j!=i) for i in range(len(T)))
    Fz=sum(r*GH(t,u,v,Z)/(t*(t-u)*(t-v)) for t,r,(u,v) in zip(T,d,TT))-(HK(Z)-Z*V*HL(Z))
    mu=sum(r*(-3*Z*Z+5*(u+v)*Z-10*u*v)/(60*t*(t-u)*(t-v)) for t,r,(u,v) in zip(T,d,TT))
    Bp=Fz*Delta*(HK(x)-x*V*HL(x))
    for t,r,(u,v) in zip(T,d,TT):
        Bp+=Fz*r*(t-x)*(Z-u)*(Z-v)*GH(t,u,v,x)/(t*(t-u)*(t-v))
    Bp+=U*V*Z**2*mu*(Z-x)*(LK(x)-(1+B+C)*V*LL(x)+U*V*(B+C+B*C))
    intq=(x*(x-P)*(x-B)*(x-C)*(x-Z)).integral()
    Qp=interp(T,tuple(q*(Z-u)*(Z-v)*intq(t) for t,q,(u,v) in zip(T,(6*U*V,V,U),TT)),x)
    return Qp,Bp

def paid_lead():
    n=4
    Fz={}
    for (i,j,u,v,z),num,den in tables['F']:
        if u+v==3:Fz[v]=Fz.get(v,K(0))+coeff(num,den)*b**i*c**j
    assert set(Fz)=={1,2} and all(Fz.values())
    C2=c*c-4*c+1;C3=c*c+c
    r2=216*C2;f2=Fz[2]
    v1=-Fz[1]/f2;z1=-C3/C2
    zR=(K(1),z1)
    assert zR[0]!=zR[1] and v1!=K(0) and r2!=K(0)
    assert max(u for (i,j,u,v,z),n,d in tables['F'] if v==2)==1
    assert max(u for (i,j,u,v,z),n,d in tables['R'] if z==2)==3
    w=[poly_root('F',a,n).shift(-1) for a in (K(0),v1)]
    zs=[poly_root('R',a,n) for a in zR]
    lead=[]
    poles=[]
    for i,j in product(range(2),repeat=2):
        q,g=poly(S({-1:K(1)}),w[i],zs[j])
        for k in range(3,6):
            assert not q[k].a and (q[k].prec is None or q[k].prec>=0)
        for k in range(4,8):
            assert not g[k].a and (g[k].prec is None or g[k].prec>=0)
        if direct:
            q0,q1,q2=(q[k] for k in range(3));b0,b1,b2,b3=(g[k] for k in range(4))
            A=q2*q2*b1-q2*q0*b3-q2*q1*b2+q1*q1*b3
            E=q2*q2*b0-q2*q0*b2+q1*q0*b3
            N=A*A*q0-A*E*q1+E*E*q2
            assert N.a and q2.a and (N.prec is None or N.ord()<N.prec)
            v=N.ord()-2*q2.ord()
            val=N.at(N.ord())/(q2.at(q2.ord())**2)
        else:
            pp=resultant(q,g,2,3)
            assert pp.a and (pp.prec is None or pp.ord()<pp.prec)
            v=pp.ord();val=pp.at(v)
        assert val!=K(0)
        poles.append(v);lead.append(val)
    assert poles==[-7,-9,-14,-16],poles
    return tuple(lead)+(f2,r2,f2**22*r2**38*prod(lead))
assert all(paid_lead())
print('Exact characteristic-zero Laurent pole orders 7, 9, 14, 16; padded degree 182.')
symbolic=False;K=Mod
Hull=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>13 and all(p%i for i in range(2,isqrt(p)+1))
    if direct:
        def h(v):
            g=0
            for k in reversed(Hull):g=(v*g+k)%p
            return g
        ns=tuple(v for v in range(p) if not h(v))
    else:
        from flint import fmpz_mod_poly_ctx
        mat=fmpz_mod_poly_ctx(p); k,nd=mat(list(Hull)).factor()
        assert int(k)==429 and all(g.degree()==j==1 for g,j in nd)
        ns=tuple(sorted(int(-x[0]/x[1]) for x,j in nd))
    assert len(ns)==6 and not (set(ns)&{0,1}) and len(set(ns))==6
    acc=[1]*7;count=0
    for a,bb,cc in permutations(ns,3):
        b,c=K(bb)/K(a),K(cc)/K(a)
        lead=paid_lead()
        assert all(lead)
        acc=[u*v.v%p for u,v in zip(acc,lead)]
        count+=1
    assert count==120 and all(acc)
    print(p,count,'all complete proper triples; four Laurent leaders, f2/r2 leaders, and actual A_B leading product:',*acc,flush=True)

