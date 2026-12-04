
#!/usr/bin/env python3
"""Exact rank-two F5 forward/scalar core with the prescribed quadratic cofactor shape.
This is only a low-order construction. mpmath intervals and exact SymPy factor checks."""
from fractions import Fraction
from functools import lru_cache
from math import prod
import mpmath as mp
import sympy as sy
mp.iv.dps=120
I=mp.iv
def Q0(z):
    r=Fraction(z);return I.mpf(r.numerator)/r.denominator
def box(a,b):return I.mpf([Q0(a).a,Q0(b).b])
def nv(v):return 0 not in I.mpf(v)
def chk(v):return 0 in I.mpf(v) and I.mpf(v).delta<Q0("1e-27")
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def pcoef(xs):
    q=[Q0(1)]
    for t in xs:
       w=[Q0(0)]*(len(q)+1)
       for j,a in enumerate(q):w[j]-=a*t;w[j+1]+=a
       q=w
    return q
def pv(pol,t):
    w=0
    for u in reversed(pol):w=w*t+u
    return w
def int01(pol):return sum(w/(j+1)for j,w in enumerate(pol))
def nodescore(nodes,mom):
    return [dot(pcoef(nodes[:i]+nodes[i+1:]),mom)/prod(t-u for j,u in enumerate(nodes)if j!=i)for i,t in enumerate(nodes)]
def solve(A,b):
    M=[list(row)+[v]for row,v in zip(A,b)]
    for i in range(len(M)):
       j=max(range(i,len(M)),key=lambda j:abs(float(I.mpf(M[j][i]).mid)))
       M[i],M[j]=M[j],M[i]
       assert nv(M[i][i])
       z=M[i][i];M[i]=[v/z for v in M[i]]
       for j in range(i+1,len(M)):
          z=M[j][i];M[j]=[x-z*y for x,y in zip(M[j],M[i])]
    y=[Q0(0)]*len(M)
    for i in range(len(M)-1,-1,-1):y[i]=M[i][-1]-dot(M[i][i+1:-1],y[i+1:])
    return y
def bisect(f,r0,r1,n=220):
    r0,r1=Fraction(r0),Fraction(r1)
    f0=f(Q0(r0));f1=f(Q0(r1))
    assert nv(f0) and nv(f1) and float(f0.mid)*float(f1.mid)<0
    sign=f0>0
    for k in range(n):
       m=(r0+r1)/2;fm=f(Q0(m))
       if not nv(fm):break
       if (fm>0)==sign:r0=m
       else:r1=m
    return box(r0,r1)

pc=[-1,21,-140,420,-630,462,-132]
kc=[-1,20,-120,300,-330,132]
k=lambda t:pv(kc,t)
p=lambda t:pv(pc,t)
K=lambda t:t*(t-1)
Q=lambda t:K(t)**2
dQ=lambda t:2*K(t)*(2*t-1)

import mpmath as mp
from fractions import Fraction
mp.mp.dps=160;mp.iv.dps=220
def cf(C,x):
 q=Fraction(x);return C.mpf(q.numerator)/q.denominator
def eps_pol(C,x,y):
 g1=1170*x**3*y-90*x**3-975*x*x*y*y-876*x*x*y+87*x*x+717*x*y*y+20*x*y-17*x-50*y*y+14*y
 g2=-41184*x**3*y**3+81495*x**3*y*y-63702*x**3*y+23031*x**3+80532*x*x*y**3-153207*x*x*y*y+115110*x*x*y-41787*x*x-43500*x*y**3+78114*x*y*y-55916*x*y+20998*x+4128*y**3-6384*y*y+4512*y-2240
 return [g1,g2]
def jac(C,x,y):
 return C.matrix([
 [3510*x*x*y-270*x*x-1950*x*y*y-1752*x*y+174*x+717*y*y+20*y-17,1170*x**3-1950*x*x*y-876*x*x+1434*x*y+20*x-100*y+14],
 [-123552*x*x*y**3+244485*x*x*y*y-191106*x*x*y+69093*x*x+161064*x*y**3-306414*x*y*y+230220*x*y-83574*x-43500*y**3+78114*y*y-55916*y+20998,
  -123552*x**3*y*y+162990*x**3*y-63702*x**3+241596*x*x*y*y-306414*x*x*y+115110*x*x-130500*x*y*y+156228*x*y-55916*x+12384*y*y-12768*y+4512]])
root=mp.findroot(lambda x,y:eps_pol(mp.mp,x,y),(mp.mpf('.69238'),mp.mpf('-.19463')),J=lambda x,y:jac(mp.mp,x,y),tol=mp.mpf('1e-141'))
cc=[mp.nstr(v,135)for v in root]
J0=jac(mp.mp,*root)**-1
JJ=[[mp.nstr(v,135)for v in row]for row in J0.tolist()]
C=mp.iv
rad=cf(C,"1e-80")
X=[C.mpf([(cf(C,u)-rad).a,(cf(C,u)+rad).b])for u in cc]
F=C.matrix(eps_pol(C,*[cf(C,u)for u in cc]));J=C.matrix([[cf(C,u)for u in row]for row in JJ])
assert max(abs(u)for u in J*F)<rad/100
assert max(sum(abs(u)for u in row)for row in (C.eye(2)-J*jac(C,*X)).tolist())<cf(C,"1e-55")
print('Guarded early x,y real root',*[mp.nstr(v,22)for v in root],flush=True)


b=Q0("1/5");x,y=X
c0=Q(b)
w=(b-x)*Q(x)/Q(b)
c1=Q(x)+dQ(b)*w
JK=lambda z:-z**3/3+z*z/2-Q0("1/6")
r0=-JK(b)/c0;r1=(w*K(b)-JK(x))/c1
ap=(r0-r1)*b*x/(x-b);be=r0-ap/b
eta=(5*(b+x)-3)/4;mu=(5*(b+x)-3)/2-5*b*x
den=b-eta-mu*(be+ap/y)
assert nv(den)
c2=((y-eta)*Q(y)+mu*JK(y))/den
ccs=[c0,c1,c2];ts=[b,x,y]
assert all(map(nv,ccs))
q0=6*ap
q1,q2=solve([[b,b*b],[x,x*x]],[K(b)*k(b)/c0-q0,K(x)*k(x)/c1-q0])
assert chk((q0+y*(q1+y*q2))*c2-K(y)*k(y))
q3=prod(-t for t in ts)
def moment(g):
    signed=lambda u:sum(c*(1-u**(j+1))/(j+1)for j,c in enumerate(g))
    return sum(signed(t)/(c*prod(t-w for l,w in enumerate(ts)if j!=l))
         for j,(t,c) in enumerate(zip(ts,ccs)))+6*ap*signed(Q0(0))/q3
test=pcoef([Q0(1),b,x,Q0(0),Q0(0)])
assert chk(moment(test))
def fitted(e):
    l=solve([[1,t,t*t]for t in [Q0(0),b,x]],
       [-Q0(1)]+[6*c*(be+ap/t-e/2)/(t-1)for t,c in zip(ts[:2],ccs[:2])])
    return [-l[0],l[0]-l[1],l[1]-l[2],l[2]]
v0=moment(fitted(Q0(0)));v1=moment(fitted(Q0(1)))
assert nv(v1-v0)
e=-v0/(v1-v0)
assert nv(e) and chk(moment(fitted(e)))
a=(1+1/e)/2
assert all(nv(a-t)for t in [Q0(0),Q0(1),b,x,y])
assert a>Q0(".44173") and a<Q0(".44174")
alpha=-ap*dQ(a);beta=K(a)-be*dQ(a)
alphaW=(a-b)*dQ(a)+Q(a)
rc=[-dQ(a)*q for q in [q0,q1,q2]]
R=lambda t:pv(rc,t)
eps=Q0("1e-15")
f=lambda t:eps*R(t)**2
dTQ=lambda t:t*dQ(t)+Q(t)
J=JK

from itertools import permutations
def interp_poly(nodes,values):
 M=[[t**j for j in range(len(nodes))]for t in nodes]
 return solve(M,values)
def padd(p,q):
 n=max(len(p),len(q))
 z=[Q0(0)]*n
 for i,v in enumerate(p):z[i]+=v
 for i,v in enumerate(q):z[i]+=v
 return z
def pmul(p,q):
 z=[Q0(0)]*(len(p)+len(q)-1)
 for i,v in enumerate(p):
    for j,u in enumerate(q):z[i+j]+=v*u
 return z
def divlin(p,t):
 z=[p[-1]]
 for u in reversed(p[1:-1]):z.append(u+t*z[-1])
 rem=p[0]+t*z[-1]
 assert chk(rem), (t,rem)
 return z[::-1]
def corr_remainder(poly):
    g=pmul([Q0(-1),Q0(1)],poly)
    Jp=[sum(v/(k+1)for k,v in enumerate(g))]+[-v/(k+1)for k,v in enumerate(g)]
    Rw=[R(t)for t in ts]
    L0=[K(t)*k(t)/r for t,r in zip(ts,Rw)]
    U0=[(beta+alpha/t)*l for l,t in zip(L0,ts)]
    for t,u in zip(ts,U0):assert chk(pv(g,t)-6*g[0]*u)
    z=[(-pv(Jp,t)+6*Jp[0]*u)/l for t,u,l in zip(ts,U0,L0)]
    dd=(z[1]-z[0])/(x-b);cc=z[0]-dd*b
    assert chk(z[2]-cc-dd*y)
    F=padd(pmul(rc,divlin(Jp,Q0(1))),pmul(kc,[-6*Jp[0]*alpha,cc-6*Jp[0]*beta,dd]))
    for v in [Q0(0),b,x,y]:F=divlin(F,v)
    assert len(F)==4 and nv(F[-1])
    return F
q1=corr_remainder(pcoef([Q0(0),b,x,y]))
L0=[K(t)*k(t)/R(t)for t in ts]
U0=[(beta+alpha/t)*l for l,t in zip(L0,ts)]
q2=corr_remainder(interp_poly([Q0(0),*ts],[Q0(1)]+[-6*u/(t-1)for u,t in zip(U0,ts)]))
Z=[ [Q0(0)]*i+list(reversed(q))+[Q0(0)]*(2-i)for q in [q1,q2]for i in range(3)]
def countinv(p):
 return sum(int(v>u)for j,u in enumerate(p)for v in p[:j])
det=sum((-1)**countinv(p)*prod(Z[i][k]for i,k in enumerate(p))for p in permutations(range(6)))
assert det>Q0("-8227.68525") and det<Q0("-8227.68524")
print("Fourth-row Sylvester determinant in (-8227.68525,-8227.68524).",flush=True)
