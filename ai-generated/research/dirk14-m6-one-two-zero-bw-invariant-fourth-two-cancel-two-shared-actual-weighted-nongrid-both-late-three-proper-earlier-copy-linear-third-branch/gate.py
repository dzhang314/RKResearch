#!/usr/bin/env python3
"""Original earlier signed openings with vanishing quadratic calibration coefficient."""
from ast import For, Module, parse
from hashlib import sha256
from itertools import permutations
from json import loads
from math import prod
from os import environ, pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct = bool(argv[1:])
here = Path(__file__).resolve().parent
roots = tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins = dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
def packet(suffix):
    name,h = next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/name for r in roots if (r/name/'SHA256SUMS').is_file() and
                sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
src = packet('-fourth-copy-no-prior-clock-locus')/'gate.py'
tree = parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L = ModuleType('fixed_exact_clock_library')
L.__file__ = str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
C = loads((packet('-fourth-copy-interposed-exceptional-local-debit-repair')/'coeffs.json').read_text())

def roles(z,a,b,c,j):
    return ((z,a,b,c),(a,z,b,c),(a,b,z,c))[j]

def homogeneous(k,d,P,Q,R,rat):
    return sum(rat(n,e)*P**(d-h-i)*Q**h*R**i for (h,i,*_),n,e in C[k])

def test(K,R,z,a,b,c,j):
    one,zero=K(1),K(0); x=R([zero,one])
    raw=roles(z,a,b,c,j); P=raw[0]; t=tuple(w/P for w in raw); z=z/P
    P,Q,T,S=t; e=one/6
    den=6*(2*Q-one)*(Q-T)
    U=Q**3*(Q-2)*(T-one)/den
    v0=homogeneous('v0',9,P,Q,T,lambda n,d:K(n)/d)
    v1=homogeneous('v1',6,P,Q,T,lambda n,d:K(n)/d)
    V=-v0/v1
    linear=L.basis(K,t[:2],False)
    ip,at,card,taps=L.interp,L.at,L.basis,L.taps
    M3,M4=card(K,t[:3],True),card(K,t,True); K3=card(K,t[:3],False)
    T2=(Q**3/6-U)/(Q-P); delta=Q/2-T2*P/Q
    H=ip(linear,(P/2,delta+e*T2/U))
    L4=ip(linear,(3*P/2,P+Q+Q**3*(Q-2*P)/(12*U)))
    Y=taps(M3,(T*T/2,T**3/3+V,T**4/4+V*at(L4,T)))
    ds=(e,U,V); rows=((P/2,zero,zero),(T2,delta,zero),Y)
    assert sum(d*w for d,w in zip(ds,Y))==V*at(H,T)
    K1=ip(K3,tuple(sum(t*d*y for t,d,y in zip(t[:3],ds,r))/d
                     for r,d in zip(rows,ds)))
    L5=ip(K3,tuple((sum(t**4*v for t,v in zip(t[:3],r))-s**5/5)/d
                     for r,s,d in zip(rows,t[:3],ds)))
    def m(s):return taps(M4,(s*s/2,s**3/3,s**4/4,s**5/5))
    def g(s):return taps(M4,(zero,one,at(L4,s),at(L5,s)))
    m0=m(S); g0=g(S)
    A1=sum((r-S)*w*d for r,w,d in zip(t[:3],m0,ds))
    B1=sum((r-S)*w*d for r,w,d in zip(t[:3],g0,ds))-(at(K1,S)-S*at(H,S))
    W=-A1/B1; D=ds+(W,)
    assert sum(d*(u+W*v) for d,u,v in zip(D,m0,g0))==W*at(H,S)
    u0=sum(d*(r-z)*w for d,r,w in zip(D,t,m(z)))
    q=x
    for r in t:q=q*(x-r)
    prim=R([zero]+[q[i]/(i+1) for i in range(6)])
    ps=tuple(r for r in t if r!=z); ds0=tuple(D[i] for i,r in enumerate(t) if r!=z)
    X0=R(list(ip(card(K,ps,False),tuple(-prim(r)/(d*(r-z)) for r,d in zip(ps,ds0)))))
    F=R(list(K1))-x*R(list(H))-sum(d*w*(R([r])-x) for d,w,r in zip(D,g(x),t))
    assert F.degree()<=3 and X0.degree()<=2
    if direct:
        rr=L.detring(K,L.syl(X0,F,2,3,zero))
    else:
        rr=L.padded(K,X0,F,2,3)
    return den,v0,v1,U,V,B1,W,u0,rr

# Direct arithmetic uses the *entire* quotient algebra. No factorization or root
# selection in this backend, and inverses are obtained only by Bezout.
class Pol:
    def __init__(t,v):
        t.a=v if isinstance(v,tuple) else L.E.trim((v%p,))
    def __add__(t,u):return Pol(L.E.add(t.a,aspol(u).a))
    __radd__=__add__
    def __mul__(t,u):return Pol(L.E.mul(t.a,aspol(u).a))
    __rmul__=__mul__
    def __pow__(t,e):
        assert e>=0
        f=Pol(1)
        for _ in range(e):f=f*t
        return f
def aspol(u):return u if isinstance(u,Pol) else Pol(u)

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        E,RR=L.E,L.RR; kmod=lambda a:Pol(a); zmod=Pol((0,1))
        qcoef=lambda a,b:E.div(a%p,b%p)
    else:
        kmod=L.fmpz_mod_poly_ctx(p); zmod=kmod.gen()
        qcoef=lambda a,b:kmod([a])*pow(b,-1,p)
    for j,want in enumerate((4,4,5)):
        out=[1]*13
        count=0
        for a,b,c in permutations(ns,3):
            P,Q,T,S=roles(zmod,kmod(a),kmod(b),kmod(c),j)
            v0=homogeneous('v0',9,P,Q,T,qcoef)
            v1=homogeneous('v1',6,P,Q,T,qcoef)
            if direct:
                assert (len(v0.a)-1,len(v1.a)-1)==((4,3),(4,4),(6,4))[j]
                vp=E.resultant(v0.a,v1.a)%p
            else:
                assert (v0.degree(),v1.degree())==((4,3),(4,4),(6,4))[j]
                vp=int(v0.resultant(v1))%p
            assert vp,(p,j,a,b,c)
            out[-2]=out[-2]*vp%p
            f=homogeneous('z0',8,P,Q,T,qcoef)+S*homogeneous('z1',7,P,Q,T,qcoef)
            if direct:
                assert len(f.a)==want+1,(p,j,a,b,c,f.a)
                lc=f.a[-1]; monic=E.sc(f.a,E.inv(lc))
                factors=(monic,)
            else:
                assert f.degree()==want,(p,j,a,b,c,f)
                lc,fs=f.factor(); lc=int(lc)
                assert prod(x**n for x,n in fs)*lc==f
                factors=tuple(x for x,n in fs for _ in range(n))
            out[-1]=out[-1]*lc%p
            for part in factors:
                K,R,z,norm,d=L.field(p,part)
                try:
                    res=test(K,R,z,K(a),K(b),K(c),j)
                    raw=roles(z,K(a),K(b),K(c),j)
                    guard1=prod(raw)*prod(raw[i]-raw[h] for i in range(4) for h in range(i))
                    guard2=prod(z-K(t) for t in (0,1,*ns))
                    gg=(guard1,guard2)+res
                    nn=tuple(norm(t) if t!=K(0) else 0 for t in gg)
                    assert all(nn),(p,j,a,b,c,part,nn)
                except (AssertionError,ZeroDivisionError) as err:
                    raise RuntimeError((p,j,a,b,c,part,err)) from err
                out[:-2]=[u*n%p for u,n in zip(out,nn)]
                count+=d
        assert count==120*want and all(out)
        print(p,j,want,count,'complete leading-unit clock roots with guard and two true timing norms:',*out,flush=True)

