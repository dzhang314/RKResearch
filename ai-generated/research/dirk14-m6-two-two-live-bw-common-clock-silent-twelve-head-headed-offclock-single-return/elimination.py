#!/usr/bin/env python3
"""Independent characteristic-zero padded resultant and Sturm certificate."""
from fractions import Fraction as Q
from math import gcd,lcm
from itertools import product
from sys import argv
direct=argv[1]=="direct"

class B:
    """Sparse Q[A,S]; high terms in lexicographic (A,S) order."""
    def __init__(self,x=0):
        if isinstance(x,dict):self.d={z:Q(v) for z,v in x.items() if v}
        elif isinstance(x,B):self.d=x.d
        else:self.d={(0,0):Q(x)} if x else {}
    def __bool__(self):return bool(self.d)
    def __add__(self,x):
        d=self.d.copy()
        for k,v in B(x).d.items():d[k]=d.get(k,0)+v
        return B(d)
    __radd__=__add__
    def __neg__(self):return B({k:-v for k,v in self.d.items()})
    def __sub__(self,x):return self+-B(x)
    def __rsub__(self,x):return B(x)+-self
    def __mul__(self,x):
        d={}
        for (i,j),v in self.d.items():
            for (l,m),w in B(x).d.items():
                k=(i+l,j+m);d[k]=d.get(k,0)+v*w
        return B(d)
    __rmul__=__mul__
    def __pow__(self,j):
        assert j>=0
        out=B(1)
        while j:
            if j&1:out*=self
            j//=2
            if j:self*=self
        return out
    def __truediv__(self,s):return self*Q(1,s)
    def __eq__(self,x):return self.d==B(x).d
    def deg(self,j):return max((k[j] for k in self.d),default=-1)
    def specialize(self,s,n=None):
        a=[Q(0)]*((self.deg(0) if n is None else n)+1)
        for (i,j),v in self.d.items():a[i]+=v*s**j
        return a

def exdiv(a,b):
    a,b=B(a),B(b)
    d={}
    (k,l)=max(b.d);u=b.d[k,l]
    while a:
        i,j=max(a.d); r,s=i-k,j-l
        assert min(r,s)>=0
        q=a.d[i,j]/u;d[r,s]=q
        a-=B({(r,s):q})*b
    return B(d)

A=B({(1,0):1});S=B({(0,1):1})
Bs=6-S; M=(3*S-6)*A+S; T=4*A+1; D=T*M
E=6*A*(S-1)+S; U=(9*S-15)*A+S; V=(15*S-21)*A+2*S
Xn=2*A*U; Yn=2*A*V
assert Yn==Xn+2*A*E
# Multiply F by 6-S to clear the fixed product ab, then keep the
# physical normalized x,y homogeneous at their common actual D.
FN=[B(0),-A*S*S,Bs*S*A+S*S*(A+Q(1,2)),
    -Bs*(A*(1+S)+S/3),Bs*(A+Q(1,4))]
def J(p):return [B(0)]+[x/(i+1) for i,x in enumerate(p)]
def mulX(a,b):
    out=[B(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
univ=[S*S,-Bs*S,Bs]
pN=mulX(mulX([B(0),B(1)],[B(-1),B(1)]),univ)
phiN=J(mulX([B(0),B(1)],univ))
expanded=[f+A*t for f,t in zip(phiN,pN)]
assert FN==expanded
if direct:FN=expanded
f0,f1,f2,f3=FN,J(FN),J(J(FN)),J(J(J(FN)))
def hom(p,n):
    k=len(p)-1
    if direct:
        out=B(0)
        for i,v in enumerate(p[::-1]):
            out=out*n+v*D**i
        return out
    return sum((v*n**i*D**(k-i) for i,v in enumerate(p)),B(0))
ffx,jfy,j2,j3=hom(f0,Xn),hom(f1,Yn),hom(f2,Yn),hom(f3,Yn)
H=exdiv(15*j2,2*A**5*(S-1)*V**3*T)
assert 315*j3==2*A**5*S*(3*A-1)*V**4*T*H
k0=S*Yn**2*(Yn-D)*ffx
k1=10*(2*S-3)*(A*E)*Xn*jfy
left0=k0*Yn+k1*Xn
left1=-D*(k0+k1)
factor=-Q(16,3)*(2*S-3)*A**6*E*U*V**2*T
Q0=exdiv(left0,factor)
Q1=exdiv(left1,factor)
Qsame=exdiv(Q0+Q1,-(5*S-6)*E)
Qnorm=(6-S)*(Q0**2+S*Q0*Q1)+S**2*Q1**2
assert (H.deg(0),H.deg(1))==(4,4)
assert (Qsame.deg(0),Qsame.deg(1))==(5,4)
assert (Qnorm.deg(0),Qnorm.deg(1))==(12,14)
assert (Q0.deg(0),Q0.deg(1))==(6,6)
assert (Q1.deg(0),Q1.deg(1))==(6,6)
print("Cleared ordinary primitive identities and exact divisor cancellations; padded bidegrees (4,4), (5,4), (12,14).")

def det(rows):
    n=len(rows)
    if direct:
        M=[[Q(t) for t in row] for row in rows]
        v=Q(1)
        for j in range(n):
            i=next((i for i in range(j,n) if M[i][j]),None)
            if i is None:return 0
            if i!=j:v=-v;M[j],M[i]=M[i],M[j]
            c=M[j][j];v*=c
            for i in range(j+1,n):
                d=M[i][j]/c
                if d:
                    for k in range(j+1,n):M[i][k]-=d*M[j][k]
                    M[i][j]=0
        return v
    assert all(z.denominator==1 for row in rows for z in row)
    M=[[int(t) for t in row] for row in rows]
    sign=1;d=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:sign=-sign;M[j],M[i]=M[i],M[j]
        c=M[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                u,r=divmod(c*M[i][k]-M[i][j]*M[j][k],d)
                assert not r
                M[i][k]=u
            M[i][j]=0
        d=c
    return sign*M[-1][-1]

def resultant(H,Qv,s):
    n,m=H.deg(0),Qv.deg(0)
    a,b=H.specialize(s,n)[::-1],Qv.specialize(s,m)[::-1]
    if direct:
        rows=[]
        for shift in range(m):rows.append([a[j-shift] if shift<=j<=shift+n else Q(0) for j in range(m+n)])
        for shift in range(n):rows.append([b[j-shift] if shift<=j<=shift+m else Q(0) for j in range(m+n)])
    else:
        rows=[[Q(0)]*k+a+[Q(0)]*(m-k-1) for k in range(m)]
        rows +=[[Q(0)]*k+b+[Q(0)]*(n-k-1) for k in range(n)]
    return det(rows)

W=[4910544,-22146048,44016696,-50410728,36251325,-16581534,4626196,-706315,46025]
def ev(p,t):
    ans=0
    for w in p[::-1]:ans=ans*t+w
    return ans
for s in range(-18,19):
    want=-59532582021696*s**16*(s-6)**5*(s-3)**6*(s-1)**6
    assert resultant(H,Qsame,s)==want
for s in range(-52,53):
    want=41338712749790434419042052276224*s**48*(s-6)**12*(s-3)**16*(s-1)**10*(4*s-3)**2*ev(W,s)
    assert resultant(H,Qnorm,s)==want
print("Universal exact padded resultants: 37 values at max degree 36, 105 values at max degree 104.")

def trim(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return p

def rem(p,q):
    p=trim(p)
    while len(p)>=len(q):
        off=len(p)-len(q); t=p[-1]/q[-1]
        for j,v in enumerate(q):p[off+j]-=t*v
        p=trim(p)
    return p

P=[Q(z) for z in W]
chain=[P,[i*x for i,x in enumerate(P) if i]]
while len(chain[-1])>1:
    r=[-x for x in rem(chain[-2],chain[-1])]
    assert r
    if not direct:
        d=lcm(*(a.denominator for a in r));r=[x*d for x in r]
        u=gcd(*(abs(int(a)) for a in r));r=[a/u for a in r]
    chain.append(r)
sgn=lambda x:1 if x>0 else -1
signs=[sgn(r[-1]) for r in chain];deg=[len(r)-1 for r in chain]
assert deg==list(range(8,-1,-1)) and signs==[1,1,1,-1,1,1,-1,1,1]
neg=[a*(-1)**d for a,d in zip(signs,deg)]
var=lambda p:sum(x!=y for x,y in zip(p,p[1:]))
assert var(neg)==var(signs)==4
print("Octic Sturm variations 4 at both infinities; no real roots.")

def at(p,s):
    return B({(i,0):v for i,v in enumerate(p.specialize(s))})
s=Q(1)
special=-32*A**5*(48*A*A+56*A+21)*T*(1-3*A)**7/315
assert at(j3,s)==special
s=Q(3,4)
special=(Q(21,4)*Q(3,4)**6/30)*A**5*(2*A-1)**2*(13*A-2)**3*(43*A*A-14*A+3)*T
assert at(j2,s)==special
assert 56**2-4*48*21==-896 and (-14)**2-4*43*3==-320
S0=Q(5,3);P0=Q(25,39)
p=(Q(0),-P0,S0+P0,-(S0+1),Q(1))
assert sum(a*(-2)**(i+2)/((i+1)*(i+2)) for i,a in enumerate(p))==Q(6044,585)
print("Exact exceptional fibers: Sigma=1, Sigma=3/4 quadratics strictly positive; x=0 gives J²p(−2)=6044/585.")

n=0; silent=0
for x,y,dx,t1,t2,vx in product((Q(0),Q(-1,3)),(Q(5,7),Q(4,5)),(Q(-7,19),Q(2,3)),
                                (Q(-4,9),Q(1,5)),(Q(1,13),Q(-9,11)),(Q(2,3),Q(-17,11))):
    d=y-x-dx
    assert d and y!=x
    for tx in (Q(0),Q(-1,9),t1*t2/d):
        L=[[dx,Q(0),Q(0)],[t1,Q(0),Q(0)],[tx,t2,Q(0)]]
        Vd=[vx,Q(-3,5),Q(2,7)]
        times=[x,y,y]
        def adv(u):return [sum((a*b for a,b in zip(row,u)),Q(0)) for row in L]
        v=adv(Vd);v2=adv(v)
        if direct:
            applied=adv([t*z for t,z in zip(times,Vd)])
            q=[t*z-w-h for t,z,w,h in zip(times,v,applied,v2)]
        else:
            q=[sum(((times[i]-times[j])*L[i][j]*Vd[j] for j in range(i)),Q(0))-v2[i] for i in range(len(L))]
        lq=adv(q)
        assert q[0]==-dx*dx*vx and q[1]==d*v[1]!=0
        assert q[2]==d*tx*vx-t2*v[1]
        assert lq[2]+dx*dx*q[2]/d==(d-dx*dx/d)*t2*v[1]
        assert bool(lq[2]+dx*dx*q[2]/d)==bool(d*d-dx*dx)
        silent+=not q[2];n+=1
assert silent
print(f"{n} exact same-clock resonant tap controls, including {silent} with Q_v=0 and no division there.")
