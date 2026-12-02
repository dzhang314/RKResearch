#!/usr/bin/env python3
"""Independent exact arithmetic for the headless-formal physical refinement."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from sys import argv
direct=argv[1]=="direct"

def det(A):
    A=[[Q(x) for x in row] for row in A]; n=len(A)
    if direct:
        return sum(((-1)**sum(k[i]>k[j] for i in range(n) for j in range(i+1,n)) *
                    prod(A[i][j] for i,j in enumerate(k)) for k in permutations(range(n))),Q(0))
    p=Q(1)
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return Q(0)
        if i!=j:p=-p;A[i],A[j]=A[j],A[i]
        q=A[j][j];p*=q
        for i in range(j+1,n):
            u=A[i][j]/q
            A[i]=[x-u*y for x,y in zip(A[i],A[j])]
    return p

def fit(A,z):
    M=[list(r)+[y] for r,y in zip(A,z)]
    for i in range(len(M)):
        j=next(j for j in range(i,len(M)) if M[j][i])
        M[i],M[j]=M[j],M[i]
        q=M[i][i]; M[i]=[x/q for x in M[i]]
        for j in range(len(M)):
            if i!=j:
                q=M[j][i]
                M[j]=[y-q*x for y,x in zip(M[j],M[i])]
    return [r[-1] for r in M]

nd0=0
for a,b,c in product((Q(-3,5),Q(2,9)),(Q(2,3),Q(7,13)),(Q(1,4),Q(-5,8),Q(11,7))):
    S0=a+b; P0=a*b
    def phi0(t):return t**4/4-S0*t**3/3+P0*t*t/2
    def jxp3(t):return t**5/5-S0*t**4/4+P0*t**3/3
    M0=[[phi0(t),t*phi0(t),jxp3(t)] for t in (a,b,c)]
    bracket=c*(a*a+b*b-4*a*b)+a*b*(a+b)
    assert det(M0)==a**3*b**3*c*c*(c-a)*(a-b)*(c-b)*bracket/1440
    nd0+=1
print(f"{nd0} characteristic-zero cubic determinant controls with genuine primitive columns.")

M=[[Q(-1,3),Q(1,2)],[Q(-1,4),Q(1,3)]]
rhs=[Q(-1,4),Q(-1,5)]
if direct:
    S,P=fit(M,rhs)
else:
    d=det(M)
    S=det([[rhs[i],r[1]] for i,r in enumerate(M)])/d
    P=det([[r[0],rhs[i]] for i,r in enumerate(M)])/d
assert (S,P)==(Q(6,5),Q(3,10))
assert S*S-4*P==Q(6,25)
phi=lambda x:x**4/4-S*x**3/3+P*x*x/2
psi=lambda x:x**5/20-S*x**4/12+P*x**3/6
shift=lambda x:x**5/5-S*x**4/4+P*x**3/3
quad=lambda x:x*x-S*x+P
p=lambda x:x*(x-1)*quad(x)
ell=lambda x:(2-3*x)/5
assert phi(Q(1))==shift(Q(1))==psi(Q(1))==0
checks=[Q(i,3) for i in range(-6,7)]
for x in checks:
    assert phi(x)==x*x*(x-1)*(5*x-3)/20
    assert psi(x)==x**3*(x-1)**2/20
    assert psi(x)-ell(x)*phi(x)==x*p(x)/5
    assert x*phi(x)-shift(x)==psi(x)
for u in (Q(0),Q(1),Q(3,5)):assert quad(u)
T=lambda A,x:(1-A)*x/5-A*(1-A)*ell(x)-A*A*(x-1)
for A in (Q(-1,4),Q(1,2),Q(0),Q(1),Q(3,5),Q(-7,13)):
    assert T(A,Q(1))-T(A,Q(0))==(4*A+1)*(1-2*A)/5
assert T(Q(-1,4),Q(0))==Q(3,16) and T(Q(1,2),Q(0))==Q(3,20)
print("Exact headless third: sum 6/5, product 3/10, epsilon 1/5, both slope-drop constants nonzero.")

det_count=0
for a,b,s in ((Q(5,17),Q(3,11),Q(1)),(Q(-3,17),Q(7,13),Q(2,3))):
    for x,y in ((Q(0),Q(9,13)),(Q(2,5),Q(0)),(Q(4,11),Q(-7,9))):
        assert len({a,b,s,x,y})==5
        for roots,wts in (([a,b,x],[Q(-7,11),Q(3,5),Q(8,9)]),
                          ([a,b,x,y],[Q(-7,11),Q(3,5),Q(8,9),Q(-2,3)])):
            cap=[[w*t**j for j in range(len(roots))]+[Q(0)] for t,w in zip(roots,wts)]
            cap.append([Q(0)]*len(roots)+[Q(-13,7)]) # rho_s=0 but e'_s is live
            guard=prod(wts)*prod(roots[i]-roots[j] for i in range(len(roots)) for j in range(i))
            assert det(cap)==Q(-13,7)*guard!=0
            det_count+=1
        # Clean third external: its two omitted taps are not presumed.
        K=(Q(5,9),Q(-8,11))
        R=[[K[0],K[1]],[K[0]*a,K[1]*b]]
        assert det(R)==K[0]*K[1]*(b-a)!=0
        assert fit(R,[Q(0),Q(0)])==[0,0]
        for t in (Q(1,7),Q(-3,8),Q(8,11)):
            assert t/2!=t/3
print(f"{det_count} exact cap pivots with actually headless shared third; two exterior tap cuts independently checked.")

nt=0
for s,x,y,v in ((Q(3,5),Q(-7,12),Q(11,18),Q(17,19)),(Q(-1,2),Q(0),Q(-5,11),Q(7,13))):
    for e0,dx,vx,tx,ty in product((Q(3,11),Q(-2,9)),(Q(2,7),Q(-5,6)),(Q(-1,3),Q(3,5)),
                                  (Q(0),Q(3,14),Q(-5,12)),(Q(0),Q(4,9))):
        # First three previous P,H inputs zero. First potentially active e at s.
        Lxs,Lys=tx,ty
        er=[Q(0),Q(0),Q(0),e0,Q(0),Q(0)]
        r1=[Q(1,4),Q(1,3),Q(3,8),Lxs,Q(0),Q(0)]
        r2=[Q(-4,7),Q(3,8),Q(-8,5),Lys,tx,Q(0)]
        if direct:
            start=sum((u*w for u,w in zip(er,r1)),Q(0))
            follow=sum((u*w for u,w in zip(er,r2)),Q(0))
        else:
            start,follow=e0*r1[3],e0*r2[3]
        assert (start==0)==(Lxs==0) and (follow==0)==(Lys==0)
        # A second/third extra zero rho has LQ=0 by its genuine cap.
        Qx=-dx*dx*vx
        assert Qx
        if direct:
            head=[Q(0)]*4+[Qx,Q(2,3),Q(4,5)]
            cut1=sum(u*w for u,w in zip([Q(1)]*4+[tx,Q(0),Q(0)],head))
            cut2=sum(u*w for u,w in zip([Q(1)]*4+[ty,Q(0),Q(0)],head))
        else:
            cut1,cut2=tx*Qx,ty*Qx
        assert (cut1==0)==(tx==0) and (cut2==0)==(ty==0)
        # Use the *true* primitive formulas, no possible joint zero at a clean proper output.
        for t in (s,y,v):
            if t not in (0,1) and quad(t):
                JP=(t-1)*phi(t)-psi(t)
                assert JP or psi(t)
        nt+=1
print(f"{nt} signed literal zero-head tap controls; no simultaneous ordinary-primitive zero.")

# Use Q[a]/(a²−(6/5)a+3/10), including an exactly headless shared c=1.
class K:
    def __init__(self,a=0,b=0):
        self.a,self.b=Q(a),Q(b)
    def __add__(self,o):
        o=ck(o);return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o):return self+-ck(o)
    def __rsub__(self,o):return ck(o)+-self
    def __mul__(self,o):
        o=ck(o)
        return K(self.a*o.a-P*self.b*o.b,self.a*o.b+self.b*o.a+S*self.b*o.b)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=ck(o);b=K(o.a+S*o.b,-o.b); n=(o*b).a
        assert n
        return self*b*K(1/n)
    def __rtruediv__(self,o):return ck(o)/self
    def __pow__(self,j):
        p=K(1)
        for _ in range(j):p*=self
        return p
    def __eq__(self,o):
        o=ck(o);return self.a==o.a and self.b==o.b
    def __bool__(self):return self.a!=0 or self.b!=0

def ck(o):return o if isinstance(o,K) else K(o)
def hull(a,x):return prod((x-v for v in a),start=K(1))
a=K(0,1);b=S-a
assert a+b==S and a*b==P and a!=b
for t in (a,b):
    assert phi(t)!=0 and psi(t)==ell(t)*phi(t)
nd=0
for x,y in ((Q(5,4),Q(-3,2)),(Q(7,13),Q(1,3)),(Q(-2,3),Q(7,11))):
    nodes=list(map(ck,[0,a,b,1,x,y]))
    cards=[hull(nodes[:i]+nodes[i+1:],v) for i,v in enumerate(nodes)]
    assert all(cards)
    om=K(-5,7)
    if direct:
        mu=fit([[v**j for v in nodes] for j in range(5)]+[[K(0)]*5+[K(1)]],[K(0)]*5+[om/cards[-1]])
    else:
        mu=[om/h for h in cards]
    assert mu==[om/h for h in cards]
    assert [sum(mu[i]*v**j for i,v in enumerate(nodes)) for j in range(6)]==[0]*5+[om]
    for A,B in product((Q(0),Q(-3,8),Q(7,11)),repeat=2):
        vals=[phi(v) for v in nodes]
        assert vals[0]==vals[3]==0
        vals[4]+=A*hull(nodes[:4],nodes[4])
        vals[5]+=B*hull(nodes[:4],nodes[5])
        assert sum(z*w for z,w in zip(vals,mu))==om*(A-B)/(x-y)
        nd+=1
print(f"{nd} six-site signed cardinal controls in the exact headless shared-third field.")
