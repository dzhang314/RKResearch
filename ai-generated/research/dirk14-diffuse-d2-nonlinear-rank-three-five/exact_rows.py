#!/usr/bin/env python3
"""Exact genuine non-collinear normalized G-height search on four proper rows."""
import sympy as s
from itertools import product
X,Y,Z,t=s.symbols("a b d t")
can=s.cancel
def calc(r,u,v,prt=True):
    p=s.S.One;e=s.Rational(1,6)
    g=[s.S.Zero,e,X,Y,Z]
    zs=[0,p,r,u,v]
    def mark(i,j):return [g[k]*zs[k]**j for k in range(i+1)]
    def fit(ys,vs):
        h=0
        for i,y in enumerate(ys):
            p=s.prod((t-x)for j,x in enumerate(ys)if j!=i)
            h+=p*vs[i]/p.subs(t,y)
        return can(h)
    P={0:s.S.Zero,1:s.S.Zero,2:s.S.One}
    A=[s.Matrix([0]),s.Matrix([s.Rational(1,2),s.Rational(1,2)])]
    def row(i):
        M=s.Matrix([[x**j for x in zs[:i+1]]for j in range(i+1)])
        v=[zs[i]**(j+1)/(j+1)+g[i]*P[j].subs(t,zs[i])for j in range(i+1)]
        return M.inv()*s.Matrix(v)
    def da(i,j):
        assert i>0
        return can((A[i].dot(s.Matrix([v**j for v in zs[:i+1]]))-zs[i]**(j+1)/(j+1))/g[i])
    def L(i,j):
        return can(A[i].dot(s.Matrix(mark(i,j)))/g[i])
    A.append(row(2))
    P[3]=fit([p,r],[da(1,3),da(2,3)])
    H=fit([p,r],[L(1,0),L(2,0)])
    A.append(row(3))
    f=can(A[3].dot(s.Matrix(mark(3,0)))-Y*H.subs(t,u))
    P[4]=fit([p,r,u],[da(1,4),da(2,4),da(3,4)])
    S=fit([p,r,u],[L(1,1),L(2,1),L(3,1)])
    A.append(row(4))
    F=can(A[4].dot(s.Matrix(mark(4,0)))-Z*H.subs(t,v))
    Q=can(A[4].dot(s.Matrix(mark(4,1)))-Z*S.subs(t,v))
    h=s.Poly(can(Q-v*F).as_numer_denom()[0],Z)
    assert h.degree()<=1
    expr=can(-h.nth(0)/h.nth(1)) if h.degree()==1 else None
    if expr is None:return None
    F2=can(F.subs(Z,expr))
    ff=s.Poly(f.as_numer_denom()[0],Y)
    qq=s.Poly(F2.as_numer_denom()[0],Y)
    E=s.Poly(s.resultant(ff,qq,Y),X)
    if prt:print("r,u,v",r,u,v,"factor",s.factor(E.as_expr()),flush=True)
    return f,F,Q,expr,E,H,S,P,A,h
