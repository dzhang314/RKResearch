#!/usr/bin/env python3
"""Actual zero-raw-helper five-row prefix over Q(sqrt(6))."""
from math import prod
from sympy import Poly, Rational as Q, simplify, sqrt, symbols

X,s,t=symbols("X s t")
cs=lambda nodes:[prod((X-b)/(a-b) for b in nodes if b!=a) for a in nodes]
J=lambda p,y:Poly(p,X).integrate().as_expr().subs(X,y)
ls,lt=[J(p,1) for p in cs([0,s,t,1])[1:3]]
e=(t-s/2)*ls*s**3/6-t**3*(t-2*s)*lt/12
s0=(6-sqrt(6))/10
t0=(6+sqrt(6))/10
tt=(5*s-3)/(5*(2*s-1))
assert simplify(tt.subs(s,s0)-t0)==0
assert simplify(e.subs(t,tt)-(10*s**2-12*s+3)**2/(720*(s-1)*(2*s-1)*(5*s-2)))==0
print("Exact regular raw-helper cubic compatibility and its unsquared quadratic shape.")

S=simplify
s,t=s0,t0
q,u=Q(2),Q(1)
assert 0<s<t<1<q
Y=[Q(0),s,t,q,u]
w=[Q(1),Q(-1),Q(-2),Q(0),Q(1)]
dot=lambda a,b:S(sum(u*v for u,v in zip(a,b)))
ls0,lt0=[S(J(p,u)) for p in cs([0,s,t,u])[1:3]]
assert ls0==Q(4,9)+sqrt(6)/36 and lt0==Q(4,9)-sqrt(6)/36
hs=S(s**3/6)
ht=S(-(s-q)*hs*ls0/((t-q)*lt0))
assert ht
h=[Q(0),hs,ht]
scale=lambda i,vals:[S(w[i]*a/w[j]) for j,a in enumerate(vals)]
M=[[Q(0)],scale(1,[s/2,s/2])]
P2=cs([0,s,t])
M.append(scale(2,[S(J(a,t)+ht*Poly(a,X).nth(2)) for a in P2]))
power=lambda j:[x**j*y for x,y in zip(Y,w)]
Ds=lambda i,j:S(dot(M[i],power(j))-w[i]*Y[i]**(j+1)/(j+1))
H=[w[i]*h[i] for i in range(3)]
assert all(S(Ds(i,2)-H[i])==0 for i in range(3))
D3=[Ds(i,3) for i in range(3)]
S0=[dot(r,H) for r in M]
line=lambda f,Y0:S(f[1]+(f[2]-f[1])*(Y0-s)/(t-s))
K3=[Q(0),S(D3[1]/H[1]),S(D3[2]/H[2])]
R0=[Q(0),S(S0[1]/H[1]),S(S0[2]/H[2])]
assert line(K3,q)==S(s+t)
row=[S(a/w[i]) for i,a in enumerate((s/t-1,1,-s/t))]
Hq=S(s*(s-t)); assert Hq
row.append(S(line(R0,q)-dot(row,H)/Hq));M.append(row)
H+=[Hq,Q(0)]
assert Ds(3,2)==Hq and Ds(3,3)==S(Hq*line(K3,q))
Au=[S(J(p,u)) for p in cs([0,s,t,u])]
assert Au[3]==0
row=[S(Au[j]/w[j]) for j in range(3)]
row+=[S(-dot(row,H)/Hq),S(Au[3]/w[4])]
assert row[3]!=0
M.append(row)
D3=[Ds(i,3) for i in range(5)]
Sh=[dot(row,H) for row in M]
assert all(len(row)==i+1 for i,row in enumerate(M))
assert all(Ds(i,0)==Ds(i,1)==0 for i in range(5))
assert all(S(Ds(i,2)-H[i])==0 for i in range(5))
assert all(Ds(4,j)==0 for j in range(5))
for i in range(1,5):
    assert S(D3[i]-H[i]*line(K3,Y[i]))==0
    assert S(Sh[i]-H[i]*line(R0,Y[i]))==0
assert all(dot(M[4],v)==0 for v in (H,[x*y for x,y in zip(Y,H)],Sh,D3))
assert 1+2*6==13 and 2*6==12
print("Actual five-row reverse prefix: zero physical weight, nonzero raw H, nonzero tap, exact scalar and marked reads.")
