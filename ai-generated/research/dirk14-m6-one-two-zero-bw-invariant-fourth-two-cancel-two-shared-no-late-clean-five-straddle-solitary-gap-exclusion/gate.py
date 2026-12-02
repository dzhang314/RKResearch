#!/usr/bin/env python3
"""The paid solitary fifth determinant, on the exact non-power opening complement."""
from ast import For, Module, parse
from hashlib import sha256
from itertools import permutations
from math import prod
from os import environ, pathsep
from pathlib import Path
from sys import argv,path
from types import ModuleType

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name,expected=(here/"PINNED.tsv").read_text().splitlines()[1].split("\t")
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==expected)
source=parent/"gate.py"
G0=parse(source.read_text(),filename=str(source))
# Import exactly the pinned definitions, not the predecessor's exhaustive runner.
assert isinstance(G0.body[-1],For) and not any(isinstance(n,For) for n in G0.body[:-1])
A=ModuleType("outside_gap_exact")
A.__file__=str(source)
path.insert(0,str(parent))
exec(compile(Module(body=G0.body[:-1],type_ignores=G0.type_ignores),str(source),"exec"),A.__dict__)
path.pop(0)
E,RR=A.E,A.RR
assert A.direct==direct

def special(a,b,mode):
    return E.div(a**(3-mode)*b**mode,6)
def opening_complement(a,b,c,r):
    m=A.projector(a,b,c,r)
    u,v=special(a,b,1),special(a,b,2)
    x0=E.div(b**3*(b-2*a)*(c-a),12*(b-c)*(b-E.div(a,2)))
    xd=E.div(b**3,6)
    assert len({0,x0,xd,u,v})==5
    for w in (u,v,v):
        m,rem=RR.quotrem(m,(-w,1))
        assert not rem
    assert len(m)==7 and m[-1]==1 and E.at(m,u) and E.at(m,v)
    return m,u,v

def openings(a,b,c,r,proj):
    if direct:
        sf=RR.squarefree(proj)
        RR.init(E,A.p,sf)
        K,S=RR.B,RR.Poly
        x=K((0,1))
        P,F,V,L1,p2,p1,U=A.equations(a,b,c,r,x,S((0,1)))
        rem=F.rem(P)
        assert rem.degree()==1
        y=-rem[0]/rem[1]
        assert P(y)==F(y)==0
        z=-x*y*V(y)/L1(y)
        assert p2(y)*z*z+p1(y)*z+x*y*U(y)==0
        assert all(w.inverse()*w==1 for w in (x,y,z))
        yield K,S,tuple(map(K,(a,b,c,r))),(K(E.div(a**3,6)),x,y,z),len(sf)-1
    else:
        from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
        RF=fmpz_mod_poly_ctx(A.p)
        m=RF(list(proj))
        k,fac=m.factor()
        assert RF([int(k)])*prod(f**j for f,j in fac)==m
        for ff,j in fac:
            assert ff.is_irreducible()
            K=fq_default_ctx(modulus=ff,var="x",check_prime=False,check_modulus=False)
            S=fq_default_poly_ctx(K)
            x=K.gen()
            def fval(f):
                out=[K(0)]*(f.degrees()[1]+1)
                for (m,n),c in f.to_dict().items():
                    out[n]+=int(c)*x**m
                return S(out)
            P,F,V,L1,p2,p1,U=map(fval,A.equations(a,b,c,r,E.XX,E.YY))
            g=P.gcd(F)
            assert g.degree()==1 and P.degree()==2
            y=-g[0]/g[1]
            assert P(y)==F(y)==K(0) and L1(y)!=K(0)
            z=-x*y*V(y)/L1(y)
            assert p2(y)*z*z+p1(y)*z+x*y*U(y)==K(0)
            assert all(w!=K(0) for w in (x,y,z))
            yield K,S,tuple(map(K,(a,b,c,r))),(K(E.div(a**3,6)),x,y,z),ff.degree()

def measured(K,R,ts,ds):
    x=R([K(0),K(1)])
    taps=[]
    ip=lambda k,v,t: A.interp(ts[:k],v,t)
    for i,(t,d) in enumerate(zip(ts,ds)):
        rhs=[t*t/2]
        if i>=1:rhs.append(t**3/3+d)
        if i>=2:rhs.append(t**4/4+d*ip(2,l4,t))
        if i>=3:rhs.append(t**5/5+d*ip(3,l5,t))
        taps.append(A.row(K,ts[:i+1],tuple(rhs)))
        if 1<=i<=3:
            j=i+2
            vals=tuple((sum(w*u**j for w,u in zip(row,ts))-t**(j+1)/(j+1))/d
                       for row,t,d in zip(taps,ts,ds))
            if i==1:l4=vals
            if i==2:l5=vals
            if i==3:l6=vals
    def signed(j,n):
        return tuple(sum(w*d*t**j for w,d,t in zip(row,ds,ts))/u
                     for row,u in zip(taps[:n],ds))
    H,K1,K2=(ip(j+2,signed(j,j+2),x) for j in range(3))
    L4,L5,L6=(ip(j,v,x) for j,v in enumerate((l4,l5,l6),2))
    g=A.row(K,ts,(K(0),K(1),L4,L5))
    G=K1-x*H-sum(w*d*(t-x) for w,d,t in zip(g,ds,ts))
    return x,G,(H,K1,K2),(L4,L5,L6)
def fifth_gate(K,R,ts,ds,s,data):
    x,G,(H,K1,K2),(L4,L5,L6)=data
    us=ts+(s,)
    const=(s*s/2,s**3/3,s**4/4,s**5/5,s**6/6)
    slope=(K(0),K(1),L4(s),L5(s),L6(s))
    ks=(H,K1,K2)
    if not direct:
        T=A.row(K,us,tuple(v+x*w for v,w in zip(const,slope)))
        W=tuple(sum(t**k*d*w for t,d,w in zip(ts,ds,T))+
                x*s**k*T[-1]-x*f(s) for k,f in enumerate(ks))
        assert all(w.degree()<=2 for w in W)
        wc=tuple(tuple(w[i] for i in range(3)) for w in W)
    else:
        T0,T1=A.row(K,us,const),A.row(K,us,slope)
        wc=tuple((sum(t**k*d*w for t,d,w in zip(ts,ds,T0)),
                  sum(t**k*d*w for t,d,w in zip(ts,ds,T1))+s**k*T0[-1]-f(s),
                  s**k*T1[-1]) for k,f in enumerate(ks))
    A0,A1,A2=(v-x*w for w,v in zip(wc[0],wc[1]))
    B0,B1,B2=(w-s*v-x*(v-s*u) for u,v,w in zip(*wc))
    assert B2==R(0) and G.degree()<=3
    F=A2*B0**2-A1*B0*B1+A0*B1**2
    assert F.degree()<=3
    q=A.syl(K,G,F,3,3)
    assert q!=K(0)
    return q

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p
    RR.init(E,p,(0,1))
    proof_product=1
    count=nc=0
    for a,b,c,r in permutations(labels,4):
        m,u,v=opening_complement(a,b,c,r)
        for mode,w in enumerate((u,v),1):
            # Audit the actual family recovery independently of the complement.
            for K,R,ts,ds,d in openings(a,b,c,r,(-w,1)):
                assert d==1
                gamma=ts[0]**(3-mode)/6
                assert tuple(gamma*t**mode for t in ts)==ds
                x,G,*_=measured(K,R,ts,ds)
                assert G==(-x*x/(6*mode) if not direct else (-x*x)*K(6*mode).inverse())
                nc+=1
        for K,R,ts,ds,len_k in openings(a,b,c,r,m):
            f=measured(K,R,ts,ds)
            for s in labels:
                if s not in (a,b,c,r):
                    proof_product=proof_product*A.norm(fifth_gate(K,R,ts,ds,K(s),f),len_k)%p
            count+=len_k
    assert count==1080 and nc==720 and proof_product
    print(p,"360 ordered quartets;",nc,"literal family roots,",count,
          "other algebraic residue roots,",2*count,
          "solitary-fifth contacts; non-family determinant norm",proof_product)
