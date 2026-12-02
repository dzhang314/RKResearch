#!/usr/bin/env python3
"""Exact monomial third-mark formula and the full rational eight-row prefix."""
from math import prod
from sympy import Matrix,Poly,QQ,Rational as Q,cancel,symbols

Y,s,t=symbols("Y s t")
R=QQ.frac_field(s,t)
x=Poly(Y,Y,domain=R)
p=x**4
m=x*(x*x-1)*(x*x-s*x+t)
f=m.exquo(x)
i=(x**3).invert(f)
K=(-m.integrate().exquo(x)*i).rem(f)
C=(m.integrate()+p*K).exquo(m)
q,r=(x*x*p).div(m)
V2=(r.integrate().exquo(x)*i).rem(f)
B2=(r.integrate()-p*V2).exquo(m)
assert C==x/2+s*x*x/(6*t)
assert cancel(q.as_expr()-Y-s)==0 and cancel(B2.as_expr()-(-s*Y/2-(s*s+2*t)*Y*Y/(6*t)))==0
assert cancel((C*q+B2).as_expr()-Y*Y*(Y*s+t)/(6*t))==0
print("True monomial fifth-proper divided third mark is Y^2(sY+t)/(6t) in exact rational functions.")

X=Poly(Y,Y,domain=QQ)
def fit(xs,ys):
    return sum((prod((X-q)/(p-q)for q in xs if q!=p)*h for p,h in zip(xs,ys)),X*0)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
r,u,z,v,w=map(Q,('1/4','-1/4','1/2','3/4','-3/10'))
a=[Q(0),Q(1),r,u,z,v,w,Q(1)]
hr=r**3/(36*(r-1))
k=hr/r**4
g=list(map(Q,[0,'1/6',0,0,0,0,0,'-1/6']))
h=[k*(x**4-6*y)for x,y in zip(a,g)]
assert k==Q(-4,27) and h[1]==0 and h[-1]==2*k and all(h[2:])
assert len(set(a[:-1]))==7 and a[1]==a[-1] and g[1]==-g[-1]
assert h[3]==-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
pw=lambda j:[x**j for x in a]
def solve(nn,m,T):
    W=[pw(j)[:nn]for j in range(m)]+([g[:nn]]if len(T)>m else [])
    M=Matrix(W)
    assert M.det()
    return list(M.inv()*Matrix(T))
la=3*(r-1)*(r-2)
A=[[Q(0)],[Q(1,2),Q(1,2)],
   solve(3,3,[r,r*r/2,r**3/3]),solve(4,4,[u,u*u/2,u**3/3,u**4/4+la*h[3]]),
   solve(5,4,[z,z*z/2,z**3/3,z**4/4+la*h[4],h[4]])]
P=fit(a[2:5],[(dot(A[j],pw(4))-a[j]**5/5)/h[j]for j in range(2,5)])
Q0=fit(a[2:5],[dot(A[j],h)/h[j]for j in range(2,5)])
A.append(solve(6,5,[v,v*v/2,v**3/3,v**4/4+la*h[5],v**5/5+P.eval(v)*h[5],h[5]]))
C0=fit(a[2:6],[(dot(A[j],pw(5))-a[j]**6/6)/h[j]for j in range(2,6)])
R0,S0=[fit(a[2:6],[dot(A[j],[x**k*y for x,y in zip(a,h)])/h[j]for j in range(2,6)])for k in (1,2)]
def T(f):
    return la*f.nth(3)+P*f.nth(4)+C0*f.nth(5)
def E(f):
    return 6*((f.eval(0)+f.eval(1))/2-f.integrate().eval(1))
def tar(y,g,h):
    return [y**(j+1)/(j+1)+g*E(X**j)+h*T(X**j).eval(y)for j in range(6)]+[
            g/2+h,h*Q0.eval(y),h*R0.eval(y),h*S0.eval(y)]
A.append(solve(7,6,tar(w,g[-2],h[-2])[:7]))
t=tar(a[-1],g[-1],h[-1])
l6=t[9]/k+6*t[6]
A.append(solve(8,7,t[:6]+[l6,t[6]]))
frames=[pw(j)for j in range(6)]+[g]+[[x**j*t for x,t in zip(a,h)]for j in range(3)]
assert frames[-1]==[k*(x**6-6*gg)for x,gg in zip(a,g)]
assert [r.degree()for r in (P,Q0,C0,R0,S0)]==[2,2,3,3,3]
assert [len(row)for row in A]==list(range(1,9))
assert [A[6][-1],A[7][-1]]==[Q(-1,10),Q(1,2)]
for j,row in enumerate(A):
    assert [dot(row,f)for f in frames]==tar(a[j],g[j],h[j])
print("All 80 literal original comparisons pass as exact rationals; actual return self is 1/2.")
