#!/usr/bin/env python3
"""Exact scalar recovery for original multiclock + reverse multiclock."""
import sympy as S
from itertools import permutations
from sympy.external.gmpy import GROUND_TYPES

x,u,v,w,ss,pp=S.symbols("x u v w ss pp")
L=42*x**4-84*x**3+56*x*x-14*x+1
H=x*L
D=4*u-2-4*w
Sb=3*u*u-1-2*w-3*w*w
Pb=(4*u*Sb-3*u*u*D)/6
G=D*x*x-Sb*x+Pb

def J(P):
    return S.expand(sum(c*x**(k[0]+1)/S.Integer(k[0]+1) for k,c in S.Poly(P,x).terms()))

def moment(P): return J(P).subs(x,1)

def prim(P,*V):
    return S.Poly(P,*V,domain=S.QQ).clear_denoms(convert=True)[1].primitive()[1].as_expr()

def factor(P,*V):
    f=S.factor_list(P,*V)[1]
    return [(S.Poly(q,*V).total_degree(), e,q) for q,e in f]

def setup(eps):
    T=x**eps*(x-1)*G*(x-u)*(x-w)
    m=[moment(T*x**j) for j in range(5-eps)]
    # Retain the same scale for the A_j so v=A1/A0 exactly.
    base_scale=S.ilcm(*[S.denom(c) for a in m for c in S.Poly(a,u,w).coeffs()])
    A=[S.expand(z*base_scale) for z in m]
    minors=[prim(A[j]*A[0]-A[j-1]*A[1],u,w) for j in range(2,len(A))]
    B=J(x*(x-u)*G)
    X=prim(H.subs(x,u)*B.subs(x,v)-H.subs(x,v)*B.subs(x,u),u,v,w)
    # u and v are true nonzero distinct, so the anchored u/v and difference
    # factors may be removed from the cross before putting v=A1/A0.
    ff=S.factor_list(X,u,v,w)[1]
    print("cross factors",[(S.Poly(f,u,v,w).total_degree(),e,f if S.Poly(f,u,v,w).total_degree()==1 else "") for f,e in ff],flush=True)
    assert len(ff)==4 and all(e==1 for f,e in ff)
    assert set(prim(f,u,v,w) for f,e in ff if S.Poly(f,u,v,w).total_degree()==1)=={v,u,u-v}
    X=next(f for f,e in ff if S.Poly(f,u,v,w).total_degree()>1)
    Cx=prim(sum(c*A[1]**i[0]*A[0]**(S.degree(X,v)-i[0])
             for i,c in S.Poly(X,v).terms()),u,w)
    return A,minors,Cx

def ufactors(P): return [(S.degree(f,u),e,f if S.degree(f,u)<=4 else "") for f,e in S.factor_list(P,u)[1]]
