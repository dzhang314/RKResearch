#!/usr/bin/env python3
import sympy as S
Y,X=S.symbols("Y X")
Q=S.Rational
Z=Q(0)
def poly(p,x=Y):return S.Poly(p,x).as_expr()
def prim(p,x=Y):
    P=S.Poly(p,x)
    return sum(c*x**(k[0]+1)/(k[0]+1) for k,c in P.terms())
def pfit(xs,ys,x=Y):
    return poly(S.interpolate(list(zip(xs,ys)),x),x)
def hull(xs,x=Y):return poly(S.prod(x-a for a in xs),x)
def val(p,t,x=Y):return p.subs(x,t)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def integ(p,x=X):return prim(p,x).subs(x,1)
def power_row(xs,m):return list(S.Matrix([[x**j for x in xs]for j in range(len(xs))]).inv()*S.Matrix(m))
def literal(ys,A,i,p):
    return dot(A[i],[p.subs(Y,t)for t in ys[:i+1]])


a,b,u=S.symbols("a b u")
mu=lambda p:integ(X*(1-X)*p)
JJ=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in range(8)]
assert all(mu(p*X**k)==0 for j,p in enumerate(JJ)for k in range(j))
nm=[mu(p*p)for p in JJ]
assert all(v>0 for v in nm)
beta=nm[6]/nm[5]
assert poly(JJ[7]-(X-Q(1,2))*JJ[6]+beta*JJ[5],X)==0
def pad(f,what):
    q,rem=S.div(f-f.subs(X,what),X-what,X)
    assert rem==0
    return q
T5=mu(pad(JJ[5],u))
T6=mu(pad(JJ[6],u))
assert poly(JJ[6].subs(X,u)*T5-JJ[5].subs(X,u)*T6+nm[5],u)==0
print("Original monic Jacobi moments, norms and the second-kind Wronskian verified exactly.")
Fa=[p.subs(X,a)for p in JJ[5:8]]
Fb=[p.subs(X,b)for p in JJ[5:8]]
C=[Fa[(j+1)%3]*Fb[(j+2)%3]-Fa[(j+2)%3]*Fb[(j+1)%3]for j in range(3)]
assert S.expand(C[0]-beta*C[2]-(b-a)*Fa[1]*Fb[1])==0
Q0=sum(x*y for x,y in zip(C,JJ[5:8]))
P,rem=S.div(Q0,(X-a)*(X-b),X,domain=S.QQ.poly_ring(a,b))
assert rem==0
pstar=X*P
F=poly(((X-1)*(X-a)*(X-b))**2,X)
f=prim(F,X)
QF,rem=S.div(f-f.subs(X,1),X-1,X)
assert rem==0 and S.degree(QF,X)==6
chi=integ(prim(pstar,X)*F)
assert S.expand(chi-nm[5]*(QF.subs(X,a)*Fb[1]-QF.subs(X,b)*Fa[1]))==0
print("The original cross-product primitive integral equals the short anchor formula identically, without a sixth-degree division.")
P0=pad(JJ[6],u)
P2=mu(P0**2)-P0.subs(X,u)*mu(P0)
cond=mu(P0*QF)-QF.subs(X,u)*mu(P0)
assert S.rem(P2,JJ[6].subs(X,u),u)==0
assert S.rem(cond,JJ[6].subs(X,u),u)==0
print("Both polar quotient identities verified modulo the actual J6(u); real positivity gives the nonzero orientation pairing.")
print("Scoped projected old-frame obstruction only, not a DIRK14 stage-count result.")
