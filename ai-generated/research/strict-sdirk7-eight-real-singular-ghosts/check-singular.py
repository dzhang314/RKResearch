#!/usr/bin/env python3
"""Exact reconnaissance for the remaining singular hidden quadratic masks."""
from itertools import product
from functools import lru_cache
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-four-clocks'))
from importlib.util import spec_from_file_location,module_from_spec
quart=Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
spec=spec_from_file_location('quartet_model',quart)
quartet=module_from_spec(spec)
sys.modules[spec.name]=quartet
spec.loader.exec_module(quartet)
from quartet_model import *
U=1+s.sqrt(2)
K=s.QQ.algebraic_field(s.sqrt(2))
kap=lambda x:1+2*x-x*x
dv=lambda x:-2+x+4*x*x-x*x*x

def as_u(F):
    return s.expand(F.subs(s.sqrt(2),u-1))

@lru_cache(None)
def exact_project(front):
    ps=ca(front,'A')
    q,p=[s.Poly(F.subs(u,U),v,domain=K.poly_ring(z)) for F in ps]
    assert q.degree()==3 and p.degree()==9
    R=s.Poly(q.resultant(p),z,domain=K)
    assert R.degree()==78
    parts=R.factor_list()[1]
    assert sorted((f.degree(),e) for f,e in parts)==[(1,24),(4,1),(4,2),(4,3),(30,1)]
    out=[]
    for f,e in parts:
        if f.as_expr()==z:continue
        A=[]
        for F in q,p:
            c=s.Poly(sum(s.Poly(a,z,domain=K).rem(f).as_expr()*v**ix[0] for ix,a in F.terms()),v)
            A.append(as_u(c.as_expr()))
        F1,F2=A
        if F1==0:F1,F2=F2,F1
        assert F1!=0
        out.append((f.degree(),e,as_u(f.as_expr()),F1,F2))
    return out

def eval_scalar(E,P,env):
    pol=s.Poly(P,*env,domain=s.QQ)
    a=E.zero
    for ex,q in pol.terms():
        v0=E.const(int(q.p)*pow(int(q.q),-1,E.p)%E.p)
        for k,x in zip(ex,env.values()):
            if k:v0=E.mul(v0,E.power(x,k))
        a=E.add(a,v0)
    return a

@lru_cache(None)
def center_models(front,rear):
    H=profile(front,u)
    K=(1+v,-2-v,s.Integer(1)) if rear=='G' else profile(rear,v)
    F,G=adv(H),adv(K)
    return (cross(H,G),cross(H,G,1),cross(F,K,1))

def square_gate(front,E,a,b,c):
    env={u:a,z:b,v:c}
    t,l,m=[eval_scalar(E,X,env) for X in center_models(front,'A')]
    if t==E.zero:return 'T zero'
    w=E.sub(E.const(2),a) if front=='Z' else E.mul(E.const(2),a)
    X=[E.mul(t,E.add(E.one,a)),E.mul(t,E.add(E.one,w)),E.mul(b,l),E.mul(b,m)]
    x8=E.sub(b,E.one)
    X.extend(E.mul(t,E.sub(x8,E.mul(E.const(i),c))) for i in [2,1,0])
    kv=eval_scalar(E,kap(v),{v:c})
    if kv==E.zero:return 'rear kappa zero'
    H=E.mul(b,t)
    if len(set(X))!=7:return ('collision',len(set(X)))
    def multiply_node(poly,x):
        pp=[E.zero]+poly
        for i,b0 in enumerate(poly):pp[i]=E.sub(pp[i],E.mul(b0,x))
        return pp
    def product_nodes(S):
        p=[E.one]
        for x in S:p=multiply_node(p,x)
        return p
    def integ(P):
        t=E.zero
        for i,f in enumerate(P):
            q0=E.mul(f,E.power(H,i))
            t=E.add(t,E.mul(q0,E.const(pow(i+1,-1,E.p))))
        return t
    def ev(ps,x):
        a=E.zero
        for b0 in ps[::-1]:a=E.add(E.mul(a,x),b0)
        return a
    pols=[product_nodes(X[:i]+X[i+1:]) for i in range(7)]
    D=[ev(p,x) for p,x in zip(pols,X)]
    W=[integ(p) for p in pols]
    if E.zero in D or E.zero in W:return 'zero cardinal guard'
    J7=E.sub(E.zero,E.mul(W[-2],kv))
    J8=E.sub(E.zero,W[-1])
    R=[E.add(E.mul(E.sub(X[-1],x),J7),E.mul(E.sub(x,X[-2]),J8)) for x in X]
    if R[0]==E.zero or R[1]==E.zero:return 'zero head r'
    phi2=a
    phi3=w if front=='Z' else E.mul(E.add(a,E.const(2)),E.const(pow(2,-1,E.p)))
    h0=E.mul(E.mul(W[0],phi2),R[1])
    h1=E.mul(E.mul(W[1],phi3),R[0])
    M=[E.add(E.mul(E.sub(X[1],x),h0),E.mul(E.sub(x,X[0]),h1)) for x in X]
    val=E.zero
    for i in range(7):
        q=E.power(E.mul(R[i],M[i]),2)
        for j in range(7):
            if j!=i:q=E.mul(q,E.mul(D[j],W[j]))
        val=E.add(val,q)
    return 'paid pass' if val!=E.zero else 'square zero'

def remu(P,uroot,p):
    PP=s.Poly(P,z,u,domain=s.QQ)
    return s.Poly(sum((int(a.p)*pow(int(a.q),-1,p)%p)*pow(uroot,k,p)*z**i
                  for (i,k),a in PP.terms()),z,modulus=p)
def field_roots(E,G):
    if len(G)==1:return []
    if len(G)==2:return [(E,E.sub(E.zero,G[0]))]
    if len(G)==3:
        discr=E.sub(E.mul(G[1],G[1]),E.mul(E.const(4),G[0]))
        if discr==E.zero:return [(E,E.mul(E.const(-pow(2,-1,E.p)),G[1]))]
        if E.power(discr,(E.size-1)//2)==E.const(-1):
            EE=Ext(E.p,G,E);return [(EE,EE.root())]
        if E.n==1:
            return [(E,E.const(t)) for t in range(E.p) if E.add(E.add(E.const(t*t),E.mul(G[1],E.const(t))),G[0])==E.zero]
        return None
    return None
def probe(front,record,p,details=False):
    m,e,f,F1,F2=record
    Us=[i for i in range(p) if (i*i-2*i-1)%p==0]
    assert len(Us)==2
    allc=[]
    for q0 in Us:
        fp=remu(f,q0,p)
        if fp.degree()!=m:return 'z shrink'
        lead, factors=fp.factor_list()
        chk=s.Poly(lead,z,modulus=p)
        for f0,e in factors:chk*=f0**e
        assert chk==fp
        for fac,exp in factors:
            E=Ext(p,[int(c) for c in fac.all_coeffs()[::-1]])
            Z=E.root();A=E.const(q0)
            assert E.power(Z,p**E.n)==Z
            for ell in s.factorint(E.n):
                x=E.sub(E.power(Z,p**(E.n//ell)),Z)
                assert x!=E.zero and E.mul(x,E.inv(x))==E.one
            if Z==E.zero:return 'z0'
            av,bv=coeffAt(F1,v,{z:Z,u:A},E),coeffAt(F2,v,{z:Z,u:A},E)
            if av[-1]==E.zero:return 'v shrink'
            g=E.gcd(av,bv)
            if not g:return ('both v zero',E.n)
            roots=field_roots(E,g)
            if roots is None:return ('v unresolved',E.n,len(g)-1)
            for C,r in roots:
                lift=lambda x:x if C is E else C.coeff(x)
                val=square_gate(front,C,lift(A),lift(Z),r)
                allc.append((E.n,len(g)-1,val))
                if val!='paid pass':return 'bad',q0,E.n,len(g)-1,val
    return 'OK',allc
def check_simple(front,rear,p):
    pp,qq=ca(front,rear)
    us=[i for i in range(p) if (i*i-2*i-1)%p==0]
    assert len(us)==2
    fs=s.Poly(J,v,modulus=p).factor_list()[1] if rear=='G' else [(s.Poly(v,v,modulus=p),1)]
    ans=[]
    for g,e in fs:
        E=Ext(p,[int(x) for x in g.all_coeffs()[::-1]])
        for a in us:
            A=E.const(a);V=E.root()
            Q,P=(coeffAt(S,z,{u:A,v:V},E) for S in (pp,qq))
            ans.append((E.n,len(E.gcd(Q,P))-1,Q[-1]!=E.zero,P[-1]!=E.zero))
    return ans

def exact_quartic(front,record):
    # Every component is an exact number field, not an overlapping projection.
    from sympy.polys.agca.extensions import FiniteExtension
    m,e,f,F1,F2=record
    assert m==4 and 1<=e<=3
    A=FiniteExtension(s.Poly(f.subs(u,U),z,domain=K))
    def lift(q):return A.convert(q.subs(u,U))
    def pgcd(p,q):
        def trim(x):
            while x and not x[-1]:x.pop()
            return x
        p,q=trim(p),trim(q)
        while q:
            iq=q[-1].inverse()
            while p and len(p)>=len(q):
                a=p[-1]*iq; i=len(p)-len(q)
                for j,b in enumerate(q):p[i+j]-=a*b
                p=trim(p)
            p,q=q,p
        assert p
        c=p[-1].inverse()
        return [a*c for a in p]
    pp,qq=[[lift(P.nth(i)) for i in range(P.degree()+1)]
        for P in [s.Poly(F1,v),s.Poly(F2,v)]]
    g=pgcd(pp,qq)
    assert g==[A.convert(e-3),A.one]
    if e==3:
        print(f'{front}A quartic multiplicity {e}: exact v=0, impossible')
        return
    V=A.convert(3-e)
    T,L,M=[lift(P.subs(v,3-e)) for P in center_models(front,'A')]
    assert T
    Z=A.generator
    nodes=[lift(1+u),lift(3-u if front=='Z' else 1+2*u),
           Z*L/T,Z*M/T,Z-A.one-2*V,Z-A.one-V,Z-A.one]
    collision=[(i+2,j+2) for i in range(7) for j in range(i+1,7) if nodes[i]==nodes[j]]
    assert collision==([(5,8)] if e==1 else [(5,7)])
    pts=[]
    for a in nodes:
        if a not in pts:pts.append(a)
    assert len(pts)==6
    P=[A.one]
    for a in pts:
        Q=[A.zero]+P
        for i,b in enumerate(P):Q[i]-=b*a
        P=Q
    value=sum((b*Z**i/A.convert(i+1) for i,b in enumerate(P)),A.zero)
    assert value
    print(f'{front}A quartic multiplicity {e}: exact v={3-e}, repeated {collision}, nonzero degree-six nodal moment')
    print(' ', A.to_sympy(value))

if __name__=='__main__':
    import warnings, time, resource
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)
    clock=time.monotonic()
    for f,r in product('ZA','ZG'):
        p=17 if r=='Z' else 23
        Q,P=ca(f,r)
        assert (s.degree(Q,z),s.degree(P,z))==(6,14)
        t=check_simple(f,r,p)
        expect=[(1,0,True,True)]*2 if r=='Z' else [(3,0,True,True)]*2
        assert t==expect,(f,r,t)
        print(f'{f}{r}: p{p}, both exact z degrees 6 and 14 preserved with coprime pair')
    for f in 'ZA':
        recs=exact_project(f)
        assert sorted((r[0],r[1]) for r in recs)==[(4,1),(4,2),(4,3),(30,1)]
        for r in recs:
            if r[0]==4:exact_quartic(f,r)
            else:
                p=23 if f=='Z' else 31
                out=probe(f,r,p)
                dims=[30,30] if f=='Z' else [1,6,23,3,12,15]
                assert out==('OK',[(d,1,'paid pass') for d in dims]),(f,out)
                print(f'{f}A degree30: p{p}, common v linear in every residue component {dims}; all guards and cleared paid square nonzero')
    print(f'all checked; {time.monotonic()-clock:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
