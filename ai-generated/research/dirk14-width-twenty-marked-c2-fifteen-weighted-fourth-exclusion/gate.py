#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from math import prod
import sys

mode = sys.argv[1]
D = [1,-27,225,-825,1485,-1287,429]
PRIMES = (1237,1493)
J2 = [Q(1,5),Q(-1),Q(1)]
J3 = [Q(-1,14),Q(9,14),Q(-3,2),Q(1)]
for j in range(2):
    assert sum(c/Q((i+j+2)*(i+j+3)) for i,c in enumerate(J3))==0
    assert sum(c/Q((i+j+2)*(i+j+3)) for i,c in enumerate(J2))==0
assert (sum(J3),sum(J2))==(Q(1,14),Q(1,5))
assert sum(c/Q(i+2) for i,c in enumerate(J3))==Q(1,280)
assert sum(c/Q(i+2) for i,c in enumerate(J2))==Q(1,60)
assert Q(1,280)-Q(1,12*14)==-Q(1,420)

def trim(xs):
    xs=list(xs)
    while xs and not xs[-1]:
        xs.pop()
    return xs

def add(f,g):
    h=[Q(0)]*max(len(f),len(g))
    for i,x in enumerate(f):h[i]+=x
    for i,x in enumerate(g):h[i]+=x
    return trim(h)

def sc(f,k):
    return trim([Q(k)*x for x in f])

def mul(f,g):
    if not f or not g:return []
    h=[Q(0)]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            h[i+j]+=x*y
    return trim(h)

def div(f,g):
    f=trim(f)
    assert g and g[-1]
    q=[Q(0)]*max(0,len(f)-len(g)+1)
    while len(f)>=len(g):
        j=len(f)-len(g)
        c=f[-1]/g[-1]
        q[j]=c
        for k,y in enumerate(g):f[j+k]-=c*y
        f=trim(f)
    return trim(q),f

def det_cols(cols,ad,ml,scale,zero,one):
    d=zero
    for s in permutations(range(3)):
        v=one
        for j in range(3):
            v=ml(v,cols[j][s[j]])
        d=ad(d,scale(v,(-1)**sum(s[j]>s[k] for j in range(3) for k in range(j+1,3))))
    return d

def exact():
    dem=list(map(Q,D))
    def red(f):return div(f,dem)[1]
    def am(f,g):return red(mul(f,g))
    def inv(f):
        a,b=dem,red(f)
        c,d=[],[Q(1)]
        while b:
            u,r=div(a,b)
            a,b=b,r
            c,d=d,add(c,sc(mul(u,d),-1))
        assert len(a)==1 and a[0]
        z=red(sc(c,1/a[0]))
        assert am(z,f)==[Q(1)]
        return z
    a=[Q(0),Q(1)]
    powers=[[Q(1)]]
    for _ in range(5):powers.append(am(powers[-1],a))
    P=[[Q(0)] for _ in range(6)]; P[5]=[Q(D[6])]
    for j in range(4,-1,-1):P[j]=add([Q(D[j+1])],am(a,P[j+1]))
    assert add([Q(D[0])],am(a,P[0]))==[]
    Pa=[am(c,x) for c,x in zip(P,powers)]
    derivative=[]
    integrand=[]
    for j,q in enumerate(Pa):
        derivative=add(derivative,q)
        integrand=add(integrand,sc(q,Q(1,j+2)))
    mu=am(integrand,inv(derivative))
    guard=add(sc(mu,Q(1,5)),[Q(-1,60)])
    nu=am(add([Q(1,280)],sc(mu,Q(-1,14))),inv(guard))
    V=[add([x],sc(nu,y)) for x,y in zip(J3,J2+[Q(0)])]
    assert V[3]==[Q(1)]
    B=[[]]+[sc(c,Q(1,j+2)) for j,c in enumerate(V)]
    def rem_t(f):
        f=list(f)
        while len(f)>3:
            lead=f.pop()
            j=len(f)-3
            for k in range(3): f[j+k]=add(f[j+k],sc(am(lead,V[k]),-1))
        return f+[[]]*(3-len(f))
    det=det_cols([rem_t(B),rem_t([[]]+B),rem_t(Pa)],add,am,sc,[],[Q(1)])
    assert am(det,inv(det))==[Q(1)]
    return (derivative,guard,mu,nu,det)

def F(a,b,p):
    return a*pow(b,-1,p)%p
def ev(q,a,p):
    r=0
    for c in reversed(q):r=(r*a+c)%p
    return r
def modular(a,p):
    P=[0]*6
    P[5]=D[6]%p
    for j in range(4,-1,-1):
        P[j]=(D[j+1]+a*P[j+1])%p
    assert (D[0]+a*P[0])%p==0
    Pa=[(c*pow(a,j,p))%p for j,c in enumerate(P)]
    derivative=sum(Pa)%p
    assert derivative
    mu=F(sum(F(c,j+2,p) for j,c in enumerate(Pa)),derivative,p)
    guard=(F(mu,5,p)-F(1,60,p))%p
    assert guard
    nu=F(F(1,280,p)-F(mu,14,p),guard,p)
    V=[(F(x.numerator,x.denominator,p)+nu*F(y.numerator,y.denominator,p))%p for x,y in zip(J3,J2+[Q(0)])]
    assert V[-1]==1
    B=[0]+[F(c,j+2,p) for j,c in enumerate(V)]
    def rem(q):
        q=list(q)
        while len(q)>3:
            c=q.pop()
            j=len(q)-3
            for k in range(3):q[j+k]=(q[j+k]-c*V[k])%p
        return q+[0]*(3-len(q))
    det=det_cols([rem(B),rem([0]+B),rem(Pa)],lambda x,y:(x+y)%p,
                 lambda x,y:(x*y)%p,lambda x,y:(x*y)%p,0,1)
    assert det
    return (derivative,guard,mu,nu,det)

data=exact() if mode=='direct' else None
print('exact clean fourth: Jacobi degree three and the literal diagonal fixed')
for p in PRIMES:
    assert D[-1]%p and all(j%p for j in (2,3,4,5,6,7,12,14,60,280,420))
    roots=tuple(a for a in range(p) if ev(D,a,p)==0)
    assert len(roots)==6 and all(roots)
    rows=[]
    for a in roots:
        if data is None:
            vals=modular(a,p)
        else:
            vals=tuple(ev([F(q.numerator,q.denominator,p) for q in h],a,p) for h in data)
            assert vals[0] and vals[1] and vals[-1]
        rows.append(vals[-1])
    print(f'{p}: all six denominators units; determinants {rows}; product {prod(rows)%p}')
