#!/usr/bin/env python3
"""Exact endpoint cross-match obstruction from the affine border pencil."""
from importlib.util import spec_from_file_location,module_from_spec
from sympy.polys.agca.extensions import FiniteExtension
from itertools import combinations
from pathlib import Path
import sys
file=Path(__file__).resolve().parent.parent/'strict-sdirk7-eight-real-equal-spacing'/'check-equal-spacing.py'
spec=spec_from_file_location('eqs',file);eqs=module_from_spec(spec);sys.modules[spec.name]=eqs;spec.loader.exec_module(eqs)
from eqs import *

def pgcd(p,q,K):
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
    if not p:return []
    h=p[-1].inverse()
    return [a*h for a in p]

@lru_cache(None)
def endpoint_data():
    q,p=[s.Poly(P.subs(z,2),v) for P in ca('A','A')]
    R=s.resultant(q.as_expr(),p.as_expr(),v)
    cases=[]
    fs=s.factor_list(R,u)[1]
    assert sorted((s.degree(f,u),e) for f,e in fs)==[(1,5),(1,7),(1,9),(2,1),(2,2),(3,3),(18,1)]
    assert any(f==u and e==9 for f,e in fs)
    for f,e in fs:
        if f==u:continue
        E=FiniteExtension(s.Poly(f,u,domain=s.QQ))
        a,b=[[E.convert(A.nth(i)) for i in range(A.degree()+1)] for A in (q,p)]
        g=pgcd(a,b,E)
        assert g
        G=sum(E.to_sympy(h)*v**i for i,h in enumerate(g))
        cases.append((f,e,G))
    return cases

def interpolation(E,U,Z,rev=False):
    A=Ops(E);h=evaluate_coeff_profile(E,U,profile('A',v));h1=A.eval(h,E.one)
    if h1==E.zero or U==E.zero:return None
    Y=[E.add(E.one,E.mul(E.const(i),U)) for i in range(3)]
    X=Y if not rev else [E.sub(Z,y) for y in Y]
    G=[E.mul(A.eval(h,y),E.inv(h1)) for y in Y]
    if E.zero in G:return None
    Q=[[],[],[]]
    for li,x,g in zip(A.lagrange(X),X,G):
        a,b=(eval_scalar(E,h,{z:Z,u:x}) for h in [l3(u),l4(u)])
        for k,h in enumerate([E.mul(a,E.inv(g)),E.mul(b,E.inv(g)),g]):
            Q[k]=A.add(Q[k],A.scale(li,h))
    return [h+[E.zero]*(3-len(h)) for h in Q]

def rank_rows(E,H):
    G=[r[:] for r in H];j=0
    for i in range(len(G[0])):
        k=next((k for k in range(j,len(G)) if G[k][i]!=E.zero),None)
        if k is None:continue
        G[j],G[k]=G[k],G[j]
        g=E.inv(G[j][i])
        for l in range(j+1,len(G)):
            a=E.mul(G[l][i],g)
            G[l]=[E.sub(x,E.mul(a,y)) for x,y in zip(G[l],G[j])]
        j+=1
    return j

def pencil_matrix(E,U,V,Z):
    A=Ops(E);H=interpolation(E,U,Z);R=interpolation(E,V,Z,True)
    if H is None or R is None:return None
    M=[[[a,E.sub(E.zero,b)] for a,b in zip(c,d)] for c,d in zip(R,H)]
    M[2]=[[a,E.sub(E.zero,b)] for a,b in zip(H[2],R[2])]
    return [A.sub(A.mul(M[i][a],M[j][b]),A.mul(M[j][a],M[i][b]))
            for i,j in combinations(range(3),2) for a,b in combinations(range(3),2)]
def check_pencil(E,U,V):
    M=pencil_matrix(E,U,V,E.const(2))
    if M is None:return 'bad guards'
    r=rank_rows(E,[row+[E.zero]*(3-len(row)) for row in M])
    h=[]
    for a in M:h=E.gcd(h,a)
    return 'pass' if r==3 else (r,len(h)-1)
def factors_checked(F,p):
    a,b=F.factor_list()
    chk=s.Poly(a,z,modulus=p)
    for f,i in b:chk*=f**i
    assert chk==F
    out=[]
    for f,i in b:
        E=Ext(p,[int(c) for c in f.all_coeffs()[::-1]])
        u0=E.root()
        assert E.power(u0,p**E.n)==u0
        for ell in s.factorint(E.n):
            t=E.sub(E.power(u0,p**(E.n//ell)),u0)
            assert t!=E.zero and E.mul(t,E.inv(t))==E.one
        out.append(E)
    return out

def probe(rec,p):
    f,e,G=rec
    if G==v:return 'exact v0'
    f=s.Poly(f,u,domain=s.QQ).monic().as_expr()
    U0=remu(f.subs(u,z),0,p)
    if U0.degree()!=s.degree(f,u):return 'u shrink'
    r=[]
    for E in factors_checked(U0,p):
        U=E.root()
        if s.degree(G,v)==1:
            h=coeffAt(G,v,{u:U},E)
            assert h[-1]==E.one
            V=E.sub(E.zero,h[0])
            r.append((E.n,1,check_pencil(E,U,V)))
        else:
            assert E.n==1
            V0=remu(G.subs(v,z),0,p)
            assert V0.degree()==s.degree(G,v)
            for EE in factors_checked(V0,p):
                r.append((E.n,EE.n,check_pencil(EE,EE.const(U[0]),EE.root())))
    return r

TESTS = {
    (1,5):(11,[(1,1,'pass'),(1,2,'pass')]),
    (1,7):(11,[(1,1,'pass'),(1,2,'pass')]),
    (2,1):(11,[(2,1,'pass')]),
    (2,2):(11,[(2,1,'pass')]),
    (3,3):(11,'exact v0'),
    (18,1):(13,[(d,1,'pass') for d in [1,1,5,5,6]]),
}
if __name__=='__main__':
    import warnings,time,resource
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)
    tic=time.monotonic()
    data=endpoint_data()
    assert {(s.degree(f,u),e) for f,e,g in data}==set(TESTS)
    exact={
      (1,5):v**3+v*v-10*v/3+s.Rational(4,3),
      (1,7):v**3-10*v*v/7-13*v/7+s.Rational(10,7),
      (2,1):v-2,(2,2):v-1,(3,3):v,
    }
    for rec in data:
        f,e,G=rec;c=(s.degree(f,u),e)
        if c in exact:assert s.expand(G-exact[c])==0
        else:assert s.degree(G,v)==1
        p,a=TESTS[c]
        assert probe(rec,p)==a
        print(f'u degree/multiplicity {c}, exact joint v deg {s.degree(G,v)}; p{p} {a}',flush=True)
    print(f'all checked; {time.monotonic()-tic:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KB peak')
