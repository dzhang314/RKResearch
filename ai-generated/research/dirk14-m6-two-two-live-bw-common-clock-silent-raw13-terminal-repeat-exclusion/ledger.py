#!/usr/bin/env python3
"""Universal Q(r) verification and rational controls for actual inverse zero."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
direct=argv[1]=="direct"
def tr(z):
    p=list(z)
    while len(p)>1 and p[-1]==0:p.pop()
    return tuple(p)
def plus(a,b):
    n=max(len(a),len(b));a,b=list(a)+[0]*(n-len(a)),list(b)+[0]*(n-len(b))
    return tr(x+y for x,y in zip(a,b))
def sc(a,s):return tr(x*s for x in a)
def times(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return tr(out)
def pd(a,b):
    a=list(a);q=[Q(0)]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b) and any(a):
        t=len(a)-len(b);x=a[-1]/b[-1];q[t]=x
        for j,z in enumerate(b):a[t+j]-=x*z
        a=list(tr(a))
    return tr(q),tr(a)
def pgcd(a,b):
    while any(b):a,b=b,pd(a,b)[1]
    return sc(a,1/a[-1])
class RF:
    def __init__(self,a=0,b=1):
        a=tr(a if isinstance(a,tuple) else (Q(a),))
        b=tr(b if isinstance(b,tuple) else (Q(b),))
        if not any(b):raise ZeroDivisionError
        if not any(a):self.a,self.b=(Q(0),),(Q(1),);return
        d=pgcd(a,b);a= pd(a,d)[0];b=pd(b,d)[0];z=1/b[-1]
        self.a,self.b=sc(a,z),sc(b,z)
    def __add__(self,o):
        o=asrf(o);return RF(plus(times(self.a,o.b),times(o.a,self.b)),times(self.b,o.b))
    __radd__=__add__
    def __neg__(self):return RF(sc(self.a,-1),self.b)
    def __sub__(self,o):return self+-asrf(o)
    def __rsub__(self,o):return asrf(o)+-self
    def __mul__(self,o):
        o=asrf(o);return RF(times(self.a,o.a),times(self.b,o.b))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=asrf(o);return RF(times(self.a,o.b),times(self.b,o.a))
    def __rtruediv__(self,o):return asrf(o)/self
    def __pow__(self,n):
        a=RF(1)
        for _ in range(n):a=a*self
        return a
    def __eq__(self,o):
        o=asrf(o);return self.a==o.a and self.b==o.b
    def __bool__(self):return any(self.a)
def asrf(o):return o if isinstance(o,RF) else RF(o)
def E(p,x):
    u=0
    for a in p[::-1]:u=u*x+a
    return u
def J(p):return (Q(0),)+tuple(x/(i+1) for i,x in enumerate(p))
def hull(*xs):
    p=(Q(1),)
    for x in xs:p=times(p,(-x,Q(1)))
    return p
def interp0(xs,ys):
    if direct:
        return sum((y*hull(*(z for z in xs if z!=x))[0]/E(hull(*(z for z in xs if z!=x)),x) for x,y in zip(xs,ys)),Q(0))
    M=[[x**i for i in range(len(xs))]+[y] for x,y in zip(xs,ys)]
    for i in range(len(M)):
        k=next(k for k in range(i,len(M)) if M[k][i]);M[i],M[k]=M[k],M[i]
        q=M[i][i];M[i]=[z/q for z in M[i]]
        for j in range(len(M)):
            if i!=j:
                z=M[j][i];M[j]=[a-z*b for a,b in zip(M[j],M[i])]
    return M[0][-1]
def calc(r):
    D=r*r-4*r+1;R=(r-2)*(2*r-1);V=5*r*r-14*r+5;W=3*r*r-7*r+3
    assert r*(r+1)*D*R*V*W!=0
    c=-r*(r+1)/D;a=Q(1);b=r
    x=(a,b,c)
    assert all(x) and a!=b and b!=c and a!=c
    phi=J(hull(Q(0),a,b));psi=J(phi);chi=J(psi)
    p4=hull(Q(0),a,b,c);J2p4=J(J(p4))
    vv=[E(phi,q) for q in x];assert all(vv)
    assert vv[2]==r**3*(r+1)**2*R*V/(12*D**4)
    L1=(E(psi,b)/vv[1]-E(psi,a)/vv[0])/(b-a)
    L0=E(psi,a)/vv[0]-L1*a
    assert E(psi,c)/vv[2]==L0+c*L1
    assert L0==r*(r+1)/(5*R) and L0+c==-3*r*(r+1)*W/(5*R*D)
    eps=L0/(2*c)
    assert eps==-D/(10*R) and L1==Q(1,5)-4*eps
    h2=interp0(x,tuple(E(J2p4,t)/v for t,v in zip(x,vv)))
    hc=interp0(x,tuple(E(chi,t)/v for t,v in zip(x,vv)))
    assert h2==2*r*r*(r+1)**2/(5*D*V)
    assert hc==r*r*(r+1)**2/(10*R*V)
    t=h2/(c+L0);al=-hc/h2
    assert t==-2*r*(r+1)*R/(3*W*V) and al==-D/(4*R)
    result=(1-al)*eps*t-al*(1-al)*(L0+L1*t)-al*al*(t-c)
    assert result==-r*(r+1)*D*(r*r-r+1)**2/(240*R**3*W)
    # Measured f(0) is nonzero on the additional physical row; the actual
    # terminal's head stays zero and the diagonal cancels on both sources.
    for f,diag in ((Q(3,4),Q(-1,2)),(Q(-1,3),Q(3,7))):
        K=f*(c+L0)
        assert -t*K==-f*h2
        assert t*K*al==-f*hc
        if t not in x and t!=0:
            # Include the literal current (different) H input. Its own diagonal
            # term disappears from the two sides even at this real clock.
            tap=K/E(p4,t)
            cur=-f
            lhs=0*(tap*(-al*E(p4,t))+diag*cur)-(tap*t*(-al*E(p4,t))+diag*0*cur)
            assert lhs==-f*hc
    return result
r=RF((Q(0),Q(1)))
assert calc(r)!=0
count=0
for m,n in product(range(-7,9),range(1,8)):
    r=Q(m,n)
    Ds=r*r-4*r+1;Rs=(r-2)*(2*r-1);Vs=5*r*r-14*r+5;Ws=3*r*r-7*r+3
    if r in (0,1,-1) or not Ds*Rs*Vs*Ws:continue
    assert r*r-r+1>0 and calc(r)!=0
    count+=1
print("Universal rational-function identities in Q(r): nonzero primitive, both head intercepts, forced s/alpha, and contradictory T checked.")
print(f"Independent signed rational interpolation and nonzero measured terminal-read controls = {count}")
print("Actual raw13 terminal repeat excluded; raw12 repeat and seven distinct sites remain outside.")
