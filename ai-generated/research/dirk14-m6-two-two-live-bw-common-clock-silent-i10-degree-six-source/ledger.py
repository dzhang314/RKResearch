#!/usr/bin/env python3
"""Exact signed and cubic-fit controls for the genuine i=10 degree-six source."""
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

def dr(p):return tr(j*z for j,z in enumerate(p) if j)
def rem(p,q):return pd(p,q)[1]
def invmod(p,q):
    r,s=q,rem(p,q);a,b=(Q(0),),(Q(1),)
    while any(s):
        t,z=pd(r,s)
        r,s=s,z
        a,b=b,plus(a,sc(times(t,b),-1))
    assert len(r)==1 and r[0]
    ans=rem(sc(a,1/r[0]),q)
    assert rem(plus(times(p,ans),(Q(-1),)),q)==(Q(0),)
    return ans
def interp_mod(vals,phi,U):
    if not direct:
        return rem(times(rem(vals,U),invmod(phi,U)),U)
    cols=[rem((Q(0),)*k+phi,U) for k in range(3)]
    rhs=rem(vals,U)
    M=[[col[i] if i<len(col) else Q(0) for col in cols]+[rhs[i] if i<len(rhs) else Q(0)] for i in range(3)]
    for i in range(3):
        j=next(j for j in range(i,3) if M[j][i]); M[i],M[j]=M[j],M[i]
        piv=M[i][i];M[i]=[x/piv for x in M[i]]
        for j in range(3):
            if i!=j:
                p=M[j][i];M[j]=[x-p*y for x,y in zip(M[j],M[i])]
    return tr(row[-1] for row in M)
def detp(A,p):
    A=[r.copy() for r in A];d=1
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]%p),None)
        if j is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];d=-d
        val=A[i][i]%p; d=d*val%p; inv=pow(val,-1,p)
        for j in range(i+1,len(A)):
            q=A[j][i]*inv%p
            A[j]=[(x-q*y)%p for x,y in zip(A[j],A[i])]
    return d%p
def modp(f,p):
    assert all(t.denominator%p for t in f)
    return [t.numerator*pow(t.denominator,-1,p)%p for t in f]
def determinants(V,G):
    ans=[]
    for p in (101,1009,1237):
        V0,G0=modp(V,p),modp(G,p)
        assert V0[-1] and G0[-1]
        M=[[0]*i+poly[::-1]+[0]*(3-i) for poly in (V0,G0) for i in range(4)]
        d=detp(M,p);assert d
        ans.append((p,V0[-1],G0[-1],d))
    return ans

def div0(F,P):
    q,r=pd(F,P)
    assert zer(r) and times(q,P)==tr(F)
    return q
def eval_residual(S,A,p,q):
    phi,psi,chi,p4,j2,ell,hc,h2,Kc,K2,ep=fit(S)
    U=p4[1:];XM1=(Q(-1),Q(1));X=(Q(0),Q(1))
    B=(3*S-6)*A+7*S-9;D=(4*A+1)*((3*S-6)*A+S)
    N=2*A*((9*S-15)*A+S)
    assert D and N
    sh=N/D
    vv=(Q(0),-4*B/D)
    m=plus(p,times(q,vv));R=plus(sc(m,A),times(q,(-sh,Q(1))))
    F=plus(times(m,phi),times(R,p4))
    m2=m[2] if len(m)>2 else Q(0); R2=R[2] if len(R)>2 else Q(0)
    eta=R2-A*m2
    assert D*m2+4*B*eta==0
    assert F[-1]==m2/4+R2==-3*(2*S-3)*(4*A+1)*eta/D and len(F)==7
    H=J(F)
    gchi=interp_mod(sc(J(chi),2),phi,U)
    g2=interp_mod(sc(J(j2),2),phi,U)
    assert zer(rem(plus(times(gchi,phi),sc(J(chi),-2)),U))
    assert zer(rem(plus(times(g2,phi),sc(J(j2),-2)),U))
    ll0=plus(plus(times(plus(m,sc(R,-1)),ell),times(R,XM1)),plus(sc(times(dr(m),hc),-1),sc(times(dr(R),h2),-1)))
    ll0=plus(ll0,plus(sc(gchi,m2),sc(g2,R2)))
    fs=E(phi,sh)+A*E(p4,sh)
    assert fs and E(U,sh)
    gamma=(E(H,sh)/fs-E(ll0,sh))/E(U,sh)
    ll=plus(ll0,sc(U,gamma))
    assert E(H,sh)==fs*E(ll,sh)
    Q5=div0(plus(times(m,H),sc(times(F,ll),-1)),p4)
    tt=plus(plus((Q(0),(1-A)*ep),sc(ell,-A*(1-A))),sc(XM1,-A*A))
    assert E(tt,sh)==0
    V4=div0(Q5,tt)
    G4=plus(times(R,plus(hc,sc(h2,A))),sc(mul(m,X,plus(Kc,sc(K2,A))),-1))
    assert len(V4)<=5 and len(G4)<=5
    return sh,fs,V4,G4,len(m),len(R),len(F)

s0,f0,V,G,_,_,_=eval_residual(Q(1,2),Q(1,3),(Q(-5),Q(-5)),(Q(-5),Q(1)))
assert (s0,f0)==(Q(6,7),Q(122,3773))
assert sc(V,4116)==tuple(map(Q,(266640,2393806,4672665,-2331025,258840)))
assert sc(G,-35280)==tuple(map(Q,(1430,10157,-12721,-916,840)))
assert len(V)==len(G)==5 and pgcd(V,G)==(Q(1),)
sgn=lambda v:(v>0)-(v<0)
assert tuple(sgn(E(V,x)) for x in map(Q,('-1/3','-1/4','0','4','5','6')))==(1,-1,1,1,-1,1)
rr=determinants(V,G)
S=Q(1,2)
f1=eval_residual(S,(9-7*S)/(3*S-6),(Q(2),Q(5)),(Q(1),Q(1)))
f2=eval_residual(S,S/(21*S-30),(Q(2),Q(5)),(Q(1),Q(1)))
assert f1[-3:]==(2,3,7)
assert f2[-3:]==(3,2,7)
# Universal leading identity after multiplying by D: degree at most two in A.
sym=RF((Q(0),Q(1)))
for A in (Q(-1,4),Q(0),Q(1),Q(3,2)):
    D=(4*A+1)*((3*sym-6)*A+sym); B=(3*sym-6)*A+7*sym-9
    assert D-(4*A+1)*B==-3*(2*sym-3)*(4*A+1)

# Actual signed ordinary moment calculations, with the physical extra zero
# weight separate from literal terminal. The comparisons are degree-only.
nodes=tuple(map(Q,(0,-2,-1,1,2,3,4,5)))
p4=hull(*nodes[:4]);ph=(Q(0),Q(0),Q(7,4),Q(-2,3),Q(1,4))
mom=0; phys=0
for mbase,Rbase in (((Q(1),Q(2)),(Q(1),Q(-1),Q(2))),
                    ((Q(2),Q(0)),(Q(-1),Q(3),Q(0))),
                    ((Q(-1),Q(1,13)),(Q(5),Q(-2),Q(-1)))):
    for repeat in (False,True):
        xx=nodes[:-1] if repeat else nodes
        H=hull(*xx);Hp=dr(H)
        if repeat:
            fzero=Q(-3,2)
            Rraw=tr(Rbase)
            rr2=Rbase[2];rho=-rr2/fzero
            mhat=(Q(0),)+mbase
            Theta=hull(*xx[4:])
            R=plus((Q(0),)+Rraw,sc(Theta,-rr2))
            m=tr(mbase)
            # Different physical split at the same numerical zero.
            pieces=(E(m,Q(0))/E(Hp,Q(0))-rho,rho)
            assert sum(pieces)==E(m,Q(0))/E(Hp,Q(0))
            assert pieces[1]*fzero==-rr2
            phys+=1
        else:
            m=tr(mbase+(Q(-1,17),));mhat=m;R=tr(Rbase);rho=Q(0)
        mu=tuple(E(m,t)/E(Hp,t) for t in xx)
        assert all(sum(w*t**j for w,t in zip(mu,xx))==0 for j in range(5))
        ff=[E(ph,t) for t in xx]
        for j,t in enumerate(xx[4:],4):
            if repeat:ff[j]+=E(Rraw,t)*E(p4,t)/E(m,t)
            else:ff[j]+=E(R,t)*E(p4,t)/E(m,t)
        assert sum(w*f for w,f in zip(mu,ff))+(rho*fzero if repeat else 0)==0
        F=plus(times(mhat,ph),times(R,p4))
        c6=F[6] if len(F)>6 else Q(0); m2=mhat[2] if len(mhat)>2 else Q(0)
        assert sum(w*t*f for w,t,f in zip(mu,xx,ff))==c6
        assert sum(w*t*E(p4,t) for w,t in zip(mu,xx))==m2
        assert sum(w*t*E(ph,t) for w,t in zip(mu,xx))==m2/4
        mom+=1
print(f"true normalized cubic fit and Q5/T degree-four sample, first post-shared G4: gcd 1, determinant checks {rr}")
print("four rational-interval V4 roots with exact signs +,-,+,+,-,+; no root-count-only closure")
print(f"signed degree-six top tests = {mom}, physically split repeated terminal controls = {phys}")
print("Separate m-leading and R-leading drops preserve exact F degree six. Proper resultant restriction only.")
