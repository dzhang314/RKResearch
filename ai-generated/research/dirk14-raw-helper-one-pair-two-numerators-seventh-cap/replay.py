#!/usr/bin/env python3
"""Verify true affine residual, original polar and the exact seventh square."""
from sympy import Add, Poly, Rational as Q, cancel, discriminant, div, expand, factor, invert, prod, resultant, symbols
Y,r,u,k,t=symbols("Y r u k t")
def J(f,y=Y):return Poly(f,Y).integrate().as_expr().subs(Y,y)
def fit(xs,fs):
    return sum(cancel(v/prod(a-c for j,c in enumerate(xs)if i!=j))*
        prod(Y-c for j,c in enumerate(xs)if i!=j) for i,(a,v) in enumerate(zip(xs,fs)))
def cf(f,n,proc=factor):
    P=Poly(f,Y)
    return Add(*(proc(P.nth(i))*Y**i for i in range(n+1)))
M=Y*(Y-r)*(Y-u)*(Y-1)
Cr=r**3/(36*(r-1)); Cu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
K=fit([r,u],[-J(M,r)/Cr,-J(M,u)/Cu])
JM=J(M,1);K1=cancel(K.subs(Y,1))
T=r*r*u+4*r*r+r*u*u-13*r*u+4*u*u
assert cancel(JM+(10*r*u-5*r-5*u+3)/60)==0
assert cancel(K1+3*(r-1)*T/(5*(2*r-u)))==0
C1=cancel(-JM/K1)
p=fit([0,r,u,1],[0,Cr,Cu,C1])
Sb=fit([r,u],[J(p,r)/Cr,J(p,u)/Cu])
N=r*r*u+r*r+r*u*u-4*r*u+u*u
assert cancel(J(p,1)-C1*Sb.subs(Y,1)-(u-1)*N**2/(12*(r-2*u)*T**2))==0
r0=-(k*k-4*k+1)/(k*(k+1)); ss={r:r0,u:k*r0}
def subst(a):return factor(a.subs(ss,simultaneous=True))
assert cancel(subst(JM)+(k*k-3*k+1)*(5*k*k-14*k+5)/(20*k*(k+1)**2))==0
assert cancel(subst(K1)-9*(k-1)*(2*k-1)*(k*k-4*k+1)*(k*k-3*k+1)/
              (5*k*k*(k-2)*(k+1)**2))==0
ps=cf(p,3,subst);Mr=Y*(Y-r0)*(Y-k*r0)*(Y-1)
sites=[r0,k*r0,1]
he=[factor(ps.subs(Y,z))for z in sites]
Sb=cf(fit(sites[:2],[J(ps,z)/h for z,h in zip(sites,he)]),1)
lam=factor(Poly(J(ps)-Sb*ps,Y).nth(4))
assert cancel(lam-k*k*(k+1)**2*(k*k-k+1)/
              (48*(k-2)*(k-1)*(2*k-1)**3*(k*k-4*k+1)))==0
assert cf(J(ps)-Sb*ps-lam*Mr,4)==0
q=J(J(ps))
Qb=cf(fit(sites,[q.subs(Y,z)/h for z,h in zip(sites,he)]),2)
A,R=div(q-Qb*ps,lam*Mr,Y)
assert cf(R,3)==0
assert cf(Qb-A*Sb+(k*k-4*k+1)*Y*(Y-1)/(5*(5*k*k-14*k+5)),2)==0
print("Original regular scalar and affine constraints give nonzero lambda and B supported exactly at the old origin/trap.")

JMpol=10*r*u-5*r-5*u+3
assert factor(resultant(JMpol,-3*(r-1)*T,u))==-54*(r-1)**2*(5*r-2)*(5*r*r-5*r+1)
assert JMpol.subs({r:Q(1,2)})==Q(1,2)
assert JMpol.subs({r:Q(2,5)})==1-u
mod=Poly(r*r-r+Q(1,5),r)
def red(x):
    a,b=cancel(x).as_numer_denom()
    return Poly(a,r).mul(invert(Poly(b,r),mod)).rem(mod).as_expr().expand()
def redY(a):return cf(a,5,red)
assert red(JMpol.subs(u,1-r))==0 and red(T.subs(u,1-r))==0
rc=red(Cr); uc=red(Cu.subs(u,1-r));sites=[r,1-r,1]
pp=cf(fit([0,*sites],[0,rc,uc,t]),3,red)
Sp=cf(fit(sites[:2],[red(J(pp,r)/rc),red(J(pp,1-r)/uc)]),1,red)
ep=red(J(pp,1)-t*Sp.subs(Y,1))
assert expand(ep-((21-30*r)*t*t+t/6+Q(1,144)-5*r/216))==0
assert red(discriminant(ep,t))==0
tr=(10*r-3)/36
assert red(ep.subs(t,tr))==0
A0=21-30*r
assert red(A0)!=0 and mod.eval(Q(7,10))!=0 and mod.eval(Q(3,10))!=0
assert cf(pp.subs(t,tr)-tr*Y*(10*Y**2-12*Y+3),3,red)==0
assert cf(Sp.subs(t,tr)-(1-Y)/2,1,red)==0
pp=t*Y*(10*Y**2-12*Y+3)
S0=(1-Y)/2; Q0=Y**2/2-7*Y/10+Q(1,5); A0=Q(2,5)-3*Y/5
M0=Y*(Y-1)*(Y**2-Y+Q(1,5));q=J(J(pp)); l0=15*t/2
assert expand(J(pp)-S0*pp-l0*M0)==0
assert expand(q-Q0*pp-l0*A0*M0)==0
assert expand(Q0-A0*S0-Y*(Y-1)/5)==0
print("Both genuine golden polar embeddings have live C1, nonzero lambda and the same collision root.")

E,h,p,Sv,Jp,a,lM=symbols("E h p S Jp a lM")
E=Jp-h*Sv
assert expand(lM*(E+a*(h-p))-(lM*a+Sv*E)*(h-p)-
              E*E-E*(lM-Jp+Sv*p))==0
print("The actual scalar/self and paired first/shifted shadow outputs force the undivided impossible square.")
