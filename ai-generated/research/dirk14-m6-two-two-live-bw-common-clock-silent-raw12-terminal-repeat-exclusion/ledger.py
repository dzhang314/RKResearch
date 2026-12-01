#!/usr/bin/env python3
"""Universal Q(S) polynomial checks for the later actual inverse-zero repeat."""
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
SA=(Q(-2),Q(-1),Q(-1,4),Q(0),Q(1,7),Q(1,3),Q(1,2),Q(1),Q(2))
assert len(set(SA))==9
S=RF((Q(0),Q(1)))
check(S,fit(S),SA)
n=0;cases=0
for r in map(Q,('-5','-3/2','-1/3','1/5','2/5','4/9','2/3','3/4','4/3','3/2','5/2','3','7/2','5')):
    d=r*r-4*r+1;c=-r*(r+1)/d
    xs=(1/c,r/c,Q(1))
    S=xs[0]+xs[1]
    assert all(xs) and len(set(xs))==3
    assert S not in (0,3,6) and (2*S-3)*(5*S-6)
    assert xs[0]*xs[1]==S*S/(6-S)
    f=fit(S)
    ph,ps,ch,p4,j2,l,hc,h2,Kc,K2,ep=f
    data=[E(ph,x) for x in xs];assert all(data)
    # The two three-site fits use different cardinal/linear solves by mode.
    assert interp0(xs,[E(ch,x)/q for x,q in zip(xs,data)])==hc[0]
    assert interp0(xs,[E(j2,x)/q for x,q in zip(xs,data)])==h2[0]
    assert all(E(hc,x)*q==E(ch,x) and E(h2,x)*q==E(j2,x) for x,q in zip(xs,data))
    cases+=check(S,f,SA);n+=1
    for Ar,R1 in ((Q(-4),Q(3,5)),(Q(-1,2),Q(7,3)),(Q(3,2),Q(0))):
        den=(4*Ar+1)*((3*S-6)*Ar+S)
        if not den:continue
        x=2*Ar*((9*S-15)*Ar+S)/den
        if x in (0,*xs):continue
        rp=(x*(Ar-R1),R1)
        FF=plus((Q(0),)+ph,times(rp,p4))
        L2=plus(plus((Q(0),)+l,sc(hc,-1)),plus(times(rp,plus((Q(-1),Q(1)),sc(l,-1))),sc(h2,-R1)))
        fx=E(ph,x)+Ar*E(p4,x)
        H1=E(ch,x)-fx*E(hc,x);H2=E(j2,x)-fx*E(h2,x)
        assert E(J(FF),x)-fx*E(L2,x)==-H1-R1*H2
        assert E(L2,Q(0))==-hc[0]-(1+l[0])*rp[0]-R1*h2[0]
print("Universal Q(S) coefficient fits plus nine exact alpha controls of a cleared degree-eight bivariate identity.")
print(f"signed rational third-clock-normalized three-head fits = {n}; exact cleared alpha controls = {cases}")
print("The later actual e′ read certifies the matching; raw12 terminal repeat is impossible in the stated chart.")
