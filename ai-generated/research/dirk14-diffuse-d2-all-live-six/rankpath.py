#!/usr/bin/env python3
"""Exact two-equation scalar-site motion for the diffuse D2 six-row prefix."""
import sys
import sympy as S
from math import prod

Y,g,t,a=S.symbols("Y g t a")
Q=S.Rational
base=[Q(i,15)for i in range(12)]+[Q(13,15),S.S.One]
eta=Q(4,15)
ys=[S.S.Zero,1,Q(1,2),Q(1,4),Q(7,4),2]
J=lambda p:S.Poly(p,Y).integrate().as_expr()
I=lambda p:J(p).subs(Y,1)
F=S.cancel
def h(xs):return S.prod(Y-u for u in xs)
def fit(xs,vs):
 return sum(v*h([x for j,x in enumerate(xs)if j!=i])/prod(x-b for j,b in enumerate(xs)if j!=i)
            for i,(x,v) in enumerate(zip(xs,vs)))
def T(p,y):return F(p.subs(Y,y))
D4=prod(ys[-1]-x for x in ys[1:-1])
def led(xs,vs):
 return F(sum(v/prod(x-b for j,b in enumerate(xs)if j!=i)
              for i,(x,v) in enumerate(zip(xs,vs))))
def reduce(k=13,report=True):
 x0=Q(k,15)
 assert x0 in base and x0 not in [q*eta for q in ys] and x0 not in [0,Q(1,3),Q(2,3),1]
 other=[x for x in base if x!=x0]
 m0={x:I((Y-t)*h([v for v in other if v!=x]))for x in other}
 m0[t]=I(h(other));assert m0[t]!=0
 c=[F(y*eta/m0[y*eta])for y in ys]
 Gn=fit([1,ys[2]],[Q(1,6)/c[1],g/c[2]])
 gg=[F(v*T(Gn,y))for v,y in zip(c,ys)]
 C=[gg,[y*a for y,a in zip(ys,gg)]]
 FF=[fit(ys,cc)for cc in C]
 pg=[F(S.Poly(p,Y).nth(5))for p in FF]
 Jg=[J(p)for p in FF]
 R=[led(ys[1:],[T(p,y)/cc for y,cc in zip(ys[1:],c[1:])])for p in Jg]
 GL=F(pg[0]*R[1]-pg[1]*R[0])
 # The genuine D3 rank on first three proper outputs, with H=(Y-1)G slope.
 r,u=ys[2:4]
 h_r=-Q(1,144)+g/6-4*g*g
 h_u=F((u-1)/(r-1)*gg[3]*h_r/g)
 g3=fit(ys[:4],gg[:4])
 C3=S.Poly(g3,Y)
 u0=[u,u*u/2,u**3/3+gg[3]]
 tau3=F((h_u+gg[3]/2-sum(T0*C3.nth(j)for j,T0 in enumerate(u0)))/C3.nth(3))
 d3r=F((Q(1,3)-4*g)*r**3+(-Q(1,24)+2*g)-r**4/4)
 e3=fit([1,r],[Q(3,2),d3r/g])
 RK=F(tau3-u**4/4-gg[3]*T(e3,u))
 P,Q0=[S.Poly(x.as_numer_denom()[0],g,t).primitive()[1].as_expr()for x in [GL,RK]]
 # Factor separately if denominators/degenerate axes introduce extraneous scalar factors.
 if report:
    print("moving index",k,"GL factors",[(S.degree(pp,g),S.degree(pp,t),ee)for pp,ee in S.factor_list(P)[1]],flush=True)
    print("rank factors",[(S.degree(pp,g),S.degree(pp,t),ee)for pp,ee in S.factor_list(Q0)[1]],flush=True)
 return locals()
