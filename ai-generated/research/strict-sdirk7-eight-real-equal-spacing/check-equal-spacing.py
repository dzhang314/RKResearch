#!/usr/bin/env python3
"""Exact equal-spacing A/A and reusable border rank certificate."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
here=Path(__file__).resolve()
other=here.parent.parent/'strict-sdirk7-eight-real-one-zero-tap'/'check-one-zero.py'
spec=spec_from_file_location('onez',other);onez=module_from_spec(spec);sys.modules[spec.name]=onez;spec.loader.exec_module(onez)
from onez import *

def valuation(P):
    return min(i[0] for i,c in P.terms())

@lru_cache(None)
def projection():
    a,b=ca('A','A')
    Q,P=[s.Poly(H.subs(v,u),z,u,domain=s.QQ) for H in (a,b)]
    assert (Q.degree(z),P.degree(z))==(6,14)
    R=s.Poly(s.resultant(Q.as_expr(),P.as_expr(),z),u,domain=s.QQ)
    assert R.degree()==192
    exp=s.Poly(u**68*(u-1)**48*(u-2)**28,u,domain=s.QQ)
    W=R.exquo(exp).monic()
    assert W.degree()==48
    zz=[]
    for j in (1,2):
        C,D=[s.Poly(E.as_expr().subs(u,j),z,domain=s.QQ) for E in (Q,P)]
        G=s.gcd(C,D)
        print('fixed',j,'z gcd',G.as_expr(),flush=True)
        if G.degree()>0:
            k=valuation(G);G=G.exquo(s.Poly(z**k,z,domain=s.QQ))
        zz.append((j,G.monic()))
    def redZ(H):
        R=s.Poly(H.as_expr(),z)
        E=sum(s.Poly(C,u,domain=s.QQ).rem(W).as_expr()*z**i[0] for i,C in R.terms())
        return s.Poly(E,z,u).clear_denoms()[1].as_expr()
    return zz,W,redZ(Q),redZ(P)

def parity(E,T,Z):
    A=Ops(E)
    h=evaluate_coeff_profile(E,T,profile('A',v))
    h1=A.eval(h,E.one)
    if h1==E.zero or T==E.zero:return 'denominator'
    x=[E.add(E.one,E.mul(E.const(j),T)) for j in range(3)]
    g=[E.mul(A.eval(h,b),E.inv(h1)) for b in x]
    if any(c==E.zero for c in g):return 'seed zero'
    mid=E.mul(Z,A.scalar(1,2))
    xx=[E.sub(b,mid) for b in x]
    L=A.lagrange(xx)
    q0,A3,A4=[],[],[]
    for n in range(3):
        env={z:Z,u:x[n]}
        c=eval_scalar(E,l3(u),env)
        d=eval_scalar(E,l4(u),env)
        q0=A.add(q0,A.scale(L[n],g[n]))
        A3=A.add(A3,A.scale(L[n],E.mul(c,E.inv(g[n]))))
        A4=A.add(A4,A.scale(L[n],E.mul(d,E.inv(g[n]))))
    q0,A3,A4=[R+[E.zero]*(3-len(R)) for R in (q0,A3,A4)]
    def d(R,S):return E.sub(E.mul(R[0],S[2]),E.mul(R[2],S[0]))
    generic=any(j!=E.zero for j in [d(q0,A3),d(q0,A4),d(A3,A4)])
    plus=any(E.mul(r,t)!=E.zero for r in [A3[0],A3[2]] for t in [A4[1],q0[1]])
    minus=(d(q0,A4)!=E.zero or any(E.mul(r,A3[1])!=E.zero for r in [q0[0],q0[2],A4[0],A4[2]]))
    return generic,plus,minus

def try_generic(W,Q,P,p):
    I=remu(W.as_expr().subs(u,z),0,p)
    assert I.degree()==W.degree()
    out=[]
    lead,fs=I.factor_list()
    check=s.Poly(lead,z,modulus=p)
    for f,e in fs:check*=f**e
    assert check==I
    for f,e in fs:
        E=Ext(p,[int(c) for c in f.all_coeffs()[::-1]])
        T=E.root()
        assert E.power(T,p**E.n)==T
        for ell in s.factorint(E.n):
            h=E.sub(E.power(T,p**(E.n//ell)),T)
            assert h!=E.zero and E.mul(h,E.inv(h))==E.one
        a,b=(coeffAt(H,z,{u:T},E) for H in (Q,P))
        if a[-1]==E.zero:return 'z shrink'
        G=E.gcd(a,b)
        if not G:return 'both zero'
        C=field_roots(E,G)
        if C is None:return 'gregarious',E.n,len(G)-1
        for K,Z in C:
            if Z==K.zero:return 'z0'
            Wp=parity(K,T if K is E else K.coeff(T),Z)
            out.append((E.n,len(G)-1,Wp))
            if Wp!=(True,True,True):return 'bad',out
    return 'OK',out

if __name__=='__main__':
    import warnings,time,resource
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)
    tic=time.monotonic()
    ex,W,Q,P=projection()
    fixed={1:(11,z*z-10*z+20),2:(13,z*z-6*z+6)}
    for j,F in ex:
        p,f=fixed[j]
        assert F.as_expr()==f
        roots=[t for t in range(p) if int(f.subs(z,t))%p==0]
        assert len(roots)==2 and 0 not in roots
        for t in roots:
            E=Ext(p,[(-t)%p,1])
            assert parity(E,E.const(j),E.root())==(True,True,True)
        print(f'fixed u=v={j}: exact quadratic pressure, p{p} roots {roots} each fail all three sigma cases')
    out=try_generic(W,Q,P,13)
    assert out==('OK',[(d,1,(True,True,True)) for d in [2,2,7,10,10,17]])
    print('degree48: p13 all preserved components 2,2,7,10,10,17 have linear z and fail all three sigma cases')
    print(f'all checked; {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
