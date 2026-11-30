"""Exact first nominal row and both delayed-repeat scalar gates."""
import sympy as S
X,u,y,a=S.symbols('X u y a')
o,i=S.S.Zero,S.S.One
fac=S.factor
def J(p,t):
    return sum(w*t**(n+1)/(n+1)for(n,),w in S.Poly(p,X).terms())
def cards(xs):
    return [S.Poly(S.prod((X-q)/(p-q)for j,q in enumerate(xs)if i0!=j),X)for i0,p in enumerate(xs)]
def row(xs,ms):
    return [fac(sum(v*ms[k]for(k,),v in p.terms())) for p in cards(xs)]
def fit(xs,ys):
    return fac(sum(y*p.as_expr()for y,p in zip(ys,cards(xs))))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mom(a,xs,k):return dot(a,[x**k if k else 1 for x in xs])
q=[o,i,u,y]
A0=[o]; A1=[i/2,i/2];hy=i/6
A3=row(q,[y**(k+1)/(k+1)for k in range(4)])
hh=fac(-hy*A3[1]/A3[2])
A2=row(q[:3],[u,u*u/2,u**3/3+hh])
T3=fit(q[1:3],[(mom(A1,q,3)-i/4)/hy,(mom(A2,q,3)-u**4/4)/hh])
hs=[o,hy,hh,o]
R0=fit(q[1:3],[dot(A1,hs)/hy,dot(A2,hs)/hh])
gy=fac(A3[1]*hy*(i-u))
M=S.prod(X-x for x in q)
assert S.cancel(hh-u*(y-2*u)*(y-u)/(6*(y-2)*(y-1)))==0
assert S.cancel(gy-y**3*(y-2*u)/(72*(y-1)))==0
assert A3[2].subs(y,2)==0 and A3[1].subs(y,2*u)==0
print("true first pseudoclean two-tap guards and actual delayed mark magnitude")
for k in [1,2]:
    t=q[k]; h=hs[k]; l0=3-k; t1=q[l0]; hj=hs[l0]
    A=([*A1,o,o]if k==1 else [*A2,o])
    C=row(q,[o,o,i,T3.subs(X,t)])
    ga=fac((t1-t)*hj*(C[l0]-A[l0]/h))
    gate=fac(J(M,t)/h+ga*J(M,y)/gy)
    E=-3*(y-1)**3/(5*(y-2)) if k==1 else -3*u**2*(y-u)**2*(y-2)*(y-1)/(5*(y-2*u)**2)
    assert S.cancel(gate-E)==0
print("both true delayed-nonflat repeat quartic gates are strict nonzero")

coords=[o,i,2,y]
A=row(coords,[y**(k+1)/(k+1)for k in range(4)])
F=X*X*(X-1)*(X-2)
g=fac(A[-1]*F.subs(X,y)-J(F,y))
assert S.cancel((g-A[1]/5)-y**3*(y-2)**3/(20*(y-1)))==0
print("early Simpson pair prevents the first separated nominally-clean clock")
z=S.symbols('z'); M3=X*(X-y)*(X-z)
E=J(M3,y)*J(X*M3,z)-J(M3,z)*J(X*M3,y)
assert S.cancel(E-y**3*z**3*(y-z)**3/120)==0
print("no proportional moments for two distinct nominally-clean labels")
