#!/usr/bin/env python3
"""Universal exact square and signed cardinal control for the original j=11 exclusion."""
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

def mul(*ps):
    out=(Q(1),)
    for p in ps:out=times(out,p)
    return out
def zer(p):return all(x==0 for x in p)
def fit(S):
    P=S*S/(6-S);U=times((Q(-1),Q(1)),(P,-S,Q(1)));p4=(Q(0),)+U
    phi=(Q(0),Q(0),P/2,-S/3,Q(1,4));psi=J(phi);chi=J(psi)
    ep=-S/(10*(2*S-3))
    ell=(-S/(5*(2*S-3)),(4*S-3)/(5*(2*S-3)))
    den=10*(2*S-3)*(5*S-6)
    hc=(S*S/den,-4*S*S/den,(10*S*S-13*S+6)/den)
    h2=plus(mul((Q(-1),Q(1)),ell),sc(hc,-2))
    Kc=(S*S/(2*den),-S*(5*S-3)/(3*den))
    K2=plus((-ep,ep),sc(Kc,-2))
    assert E(phi,Q(1))==(2*S-3)*(5*S-6)/(12*(6-S))
    assert zer(plus(plus(psi,sc(mul(ell,phi),-1)),sc((Q(0),)+p4,-ep)))
    assert zer(plus(plus(chi,sc(mul(hc,phi),-1)),sc((Q(0),)+times(p4,Kc),-1)))
    jp=J(p4);j2=J(jp)
    assert zer(plus(plus(j2,sc(mul(h2,phi),-1)),sc((Q(0),)+times(p4,K2),-1)))
    return phi,psi,chi,p4,j2,ell,hc,h2,Kc,K2,ep
def check(S,f,asamps):
    phi,psi,chi,p4,j2,ell,hc,h2,Kc,K2,ep=f
    D0=1+ell[0]
    H=60*(2*S-3)*(5*S-6)
    for A in asamps:
        # A-polynomial identity before specialization: the following cleared
        # numerator has degree at most 8 in A. Nine distinct Q points suffice
        # over Q(S), including A=-1/4 at which D=0 identically.
        D=(4*A+1)*((3*S-6)*A+S);N=2*A*((9*S-15)*A+S)
        F=6*A*(S-1)+S
        assert N-D==(A-1)*F
        al=1-A
        t0=-A*al*ell[0]+A*A
        t1=al*ep-A*al*ell[1]-A*A
        assert 10*(2*S-3)*t0==N
        assert -10*(2*S-3)*t1==D
        aa=plus((Q(0),)+Kc,sc(hc,-A))
        bb=plus((Q(0),)+K2,sc(h2,-A))
        G=plus(mul((h2[0],-D0),aa),mul((-hc[0],-D0*A),bb))
        assert len(G)<=4
        cross=sum((z*N**p*D**(3-p) for p,z in enumerate(G)),Q(0))
        assert H*cross==-N**2*F**2*D
        if not isinstance(S,RF) and D:
            X=N/D
            assert E(G,X)==-X*X*F*F/H
            assert E((t0,t1),X)==0
    return len(asamps)

def clear2(p,N,D):
    return sum((q*N**j*D**(2-j) for j,q in enumerate(p)),Q(0))
def verify_grid(S,params):
    ph,psi,chi,p4,j2,ell,hc,h2,Kc,K2,ep=fit(S)
    X=(Q(0),Q(1));XM1=(Q(-1),Q(1))
    n=slopes=0
    for A in params:
        D=(4*A+1)*((3*S-6)*A+S)
        V=(9*S-15)*A+S
        N=2*A*V
        B=(3*S-6)*A+7*S-9
        E0=6*A*(S-1)+S
        U=21*A*S-30*A-S
        assert 4*A*B-U==D and N-D==(A-1)*E0
        tt=plus(plus((Q(0),(1-A)*ep),sc(ell,-A*(1-A))),sc(XM1,-A*A))
        assert 10*(2*S-3)*tt[0]==N and -10*(2*S-3)*(tt[1] if len(tt)>1 else Q(0))==D
        aa=plus((Q(0),)+Kc,sc(hc,-A));bb=plus((Q(0),)+K2,sc(h2,-A))
        assert 6*(5*S-6)*clear2(aa,N,D)==-A*A*E0*E0*U
        assert 3*(5*S-6)*clear2(bb,N,D)==2*A*A*E0*E0*B
        slopes+=1
        for M0,eta in ((Q(1),Q(0)),(Q(0),Q(1)),(Q(1),Q(1))):
            # Work in the ordinary polynomial ring after the single D^2
            # homogeneous clearing. No unverified specialization is divided.
            mh=(D*M0,-4*B*eta)
            rh=plus(sc(mh,A),sc((-N,D),eta));m1=mh[1]
            r1=rh[1] if len(rh)>1 else Q(0)
            ll=plus(plus(mul(plus(mh,sc(rh,-1)),ell),mul(rh,XM1)),plus(sc(hc,-m1),sc(h2,-r1)))
            FF=plus(mul(mh,ph),mul(rh,p4))
            PP=plus(mul(mh,X,plus(sc(plus(plus(mh,sc(rh,-1)),sc(XM1,-r1)),ep),sc(Kc,2*r1-m1))),
                    sc(mul(rh,ll),-1))
            ltail=(D*M0-2*eta*V,-10*eta*(2*S-3))
            # Inspect the original polynomial division and the full cleared square, coefficient by coefficient.
            lhs=plus(mul(mh,J(FF)),sc(mul(FF,ll),-1))
            assert zer(plus(lhs,sc(mul(p4,PP),-1)))
            assert zer(plus(PP,sc(mul(tt,ltail,ltail),-1)))
            n+=1
    return n,slopes

AS=(Q(-2),Q(-1),Q(-1,4),Q(0),Q(1,5),Q(1),Q(5,3))
assert len(set(AS))==7
# Cleared total alpha degree <=6 and homogeneous degree two in M0,eta.
# Universal denominator clearing checked over the exact coefficient field Q(S).
S=RF((Q(0),Q(1)))
assert verify_grid(S,AS)==(21,7)
numeric=slopes_n=0
for ratio in map(Q,('-5','-3/2','-1/3','1/5','2/5','4/9','2/3','3/4','4/3','3/2','5/2','3','7/2','5')):
    c=-ratio*(ratio+1)/(ratio*ratio-4*ratio+1)
    u,v,w=1/c,ratio/c,Q(1)
    S=u+v
    f=fit(S)
    phi,psi,chi,p4,j2,ell,hc,h2,Kc,K2,ep=f
    points=(u,v,w)
    vals=[E(phi,x) for x in points]
    assert all(vals) and len(set(points))==3
    assert interp0(points,[E(chi,x)/q for x,q in zip(points,vals)])==hc[0]
    assert interp0(points,[E(j2,x)/q for x,q in zip(points,vals)])==h2[0]
    a,b=verify_grid(S,AS);numeric+=a;slopes_n+=b

signed=zero=constant=0
support=tuple(map(Q,(0,-5,-2,1,2,3,4)))
p=hull(*support[:4]);H=hull(*support)
Hd=tuple(j*a for j,a in enumerate(H) if j)
for coeff in ((Q(1),Q(0)),(Q(1),Q(2)),(Q(-2),Q(1)),(Q(-3),Q(1)),(Q(-4),Q(1))):
    MMM=tuple(E(coeff,t) for t in support)
    seen=tuple(v/E(Hd,t) for t,v in zip(support,MMM))
    assert all(sum(v*t**j for v,t in zip(seen,support))==0 for j in range(5))
    assert any(seen)
    # Arithmetic controls include zero m on any of s,x,z0, and constant m.
    for R0,R1 in ((Q(2),Q(1)),(Q(-3),Q(2)),(Q(1),Q(-1))):
        if any(not j for j in MMM[-3:]):
            R0,R1=3*coeff[0],3*coeff[1]
            zero+=1
        if not coeff[1]:constant+=1
        al=[(R0+R1*t)/m if m else Q(-2) for m,t in zip(MMM[-3:],support[-3:])]
        assert all(m*a==R0+R1*t for m,a,t in zip(MMM[-3:],al,support[-3:]))
        phi=(Q(0),Q(0),Q(-5),Q(2,3),Q(1,4))
        f=[E(phi,t) for t in support]
        for j in range(3):
            k=j+4
            f[k]+=al[j]*E(p,support[k])
        assert sum(v*w for v,w in zip(seen,f))==0
        signed+=1
print("Universal Q(Σ) slopes and cleared square: seven exact alpha coefficients, three homogeneous pairs, including cleared Δ=0.")
print(f"signed rational three-head normalized square controls = {numeric}; shared slope factorizations = {slopes_n}")
print(f"signed seven-site affine barycentric checks = {signed} ({zero} zero-numerator and {constant} constant-numerator controls)")
print("Three distinct actual roots impossible. With separately pinned repeats and quotient, full original j=11 placement excluded.")
