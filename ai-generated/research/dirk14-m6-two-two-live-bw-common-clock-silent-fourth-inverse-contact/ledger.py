#!/usr/bin/env python3
"""Exact fourth inverse sanity checks: Fraction polynomials and quadratic field."""
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv

direct=argv[1]=='direct'
def C(*p): return tuple(map(F,p))
def trim(p):
    p=list(p)
    while len(p)>1 and not p[-1]: p.pop()
    return tuple(p)
def add(*ps): return trim(sum((p[i] for p in ps if i<len(p)),F(0)) for i in range(max(map(len,ps))))
def sc(p,a): return trim(x*a for x in p)
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return trim(r)
def EV(p,x): return sum((a*x**i for i,a in enumerate(p)),F(0))
def J(p):return (F(0),)+tuple(x/(i+1) for i,x in enumerate(p))
def knots(*xs):
    z=C(1)
    for x in xs:z=mul(z,C(-x,1))
    return z
def div(p,q):
    r=list(p); z=[F(0)]*max(1,len(p)-len(q)+1)
    while len(r)>=len(q) and any(r):
        i=len(r)-len(q); a=r[-1]/q[-1]; z[i]=a
        for j,x in enumerate(q): r[i+j]-=a*x
        r=list(trim(r))
    return trim(z),trim(r)
def div0(p,q):
    z,r=div(p,q)
    assert not any(r) and p==mul(z,q)
    return z
def gcd(p,q):
    while any(q): p,q=q,div(p,q)[1]
    return sc(p,1/p[-1])
def gauss(A,b):
    m=[list(row)+[y] for row,y in zip(A,b)]
    n=len(m)
    for i in range(n):
        k=next(k for k in range(i,n) if m[k][i])
        m[k],m[i]=m[i],m[k]
        v=m[i][i]
        m[i]=[x/v for x in m[i]]
        for j in range(n):
            if i==j: continue
            v=m[j][i]
            m[j]=[x-v*y for x,y in zip(m[j],m[i])]
    return trim(row[-1] for row in m)
def inter(xs,ys,card):
    if not card:return gauss([[x**i for i in range(len(xs))] for x in xs],ys)
    p=C(0)
    for x,y in zip(xs,ys):
        L=knots(*(z for z in xs if x!=z))
        p=add(p,sc(L,y/EV(L,x)))
    return p
D=C(1,-27,225,-825,1485,-1287,429)
ref=C(0)
for i in range(len(D)-1,-1,-1): ref=add(mul(ref,C(1,-1)),C(D[i]))
assert ref==D
def build(a,b,card):
    d=a*a+b*b-4*a*b
    assert d
    c=-a*b*(a+b)/d
    X=(a,b,c)
    U=knots(*X)
    p=mul(C(0,1),U)
    phi=J(knots(F(0),a,b)); psi=J(phi); JJ=J(J(p))
    assert len(set(X))==3 and all(X)
    assert all(EV(phi,x)*EV(D,x) for x in X)
    Q=inter(X,tuple(EV(D,x)/EV(phi,x) for x in X),card)
    L=inter(X,tuple(EV(psi,x)/EV(phi,x) for x in X),card)
    assert len(L)<=2 and EV(phi,a)==a**3*(2*b-a)/12
    assert L[0]==-a*b*(a+b)/(5*(2*b-a)*(2*a-b))
    e=L[0]/(2*c)
    l1=L[1] if len(L)==2 else F(0)
    assert e==F(1,20)-l1/4
    assert add(psi,sc(mul(L,phi),-1))==sc(mul(C(0,0,1),U),e)
    V=div0(add(D,sc(mul(Q,phi),-1)),U)
    assert len(V)<=4 and V[0]==1/EV(U,F(0))
    G7=add(mul(add(mul(C(0,1),Q),sc(V,-1)),add(sc(mul(C(0,0,1),Q),e),sc(mul(L,V),-1))),sc(mul(C(-c,1),mul(V,V)),-1))
    H=inter(X,tuple(EV(JJ,x)/EV(phi,x) for x in X),card)
    G5=div0(add(mul(Q,JJ),sc(mul(D,H),-1)),U)
    assert 0<len(G7)<=8 and 0<len(G5)<=6 and any(G5) and any(G7)
    assert G7[0]==(L[0]+c)*V[0]**2
    for x in map(F,('-2','-1/2','1/2','3/5','1','3/2','2')):
        if x in X or not EV(Q,x): continue
        f=EV(D,x)/EV(Q,x); delta=f-EV(phi,x)
        A=EV(psi,x)-EV(L,x)*f
        assert ((EV(p,x)-delta)*A-(x-c)*delta**2)*EV(Q,x)**2==EV(G7,x)*EV(U,x)**2
        # Raw fourth row: earlier p4 and xp4 inputs vanish; the actual
        # candidate diagonal terms cancel at this explicit arbitrary diagonal.
        diag=F(-2,3)
        left=x*(diag*EV(p,x)-EV(J(p),x))-(diag*x*EV(p,x)-EV(J(mul(C(0,1),p)),x))
        assert left==-EV(JJ,x)
        assert EV(G5,x)*EV(U,x)==EV(Q,x)*(EV(JJ,x)-f*EV(H,x))
    return c,G7,G5,Q,L
def det_mod(A,p):
    A=[r.copy() for r in A]; d=1
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]%p),None)
        if j is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];d=-d
        v=A[i][i]%p;d=d*v%p; inv=pow(v,-1,p)
        for j in range(i+1,len(A)):
            z=A[j][i]*inv%p
            A[j]=[(x-z*y)%p for x,y in zip(A[j],A[i])]
    return d%p
def reduce_poly(f,p):
    assert all(x.denominator%p for x in f)
    return [x.numerator*pow(x.denominator,-1,p)%p for x in f]
def sylv(f,g,m,n):
    assert len(f)==m+1 and len(g)==n+1
    # Descending coefficient rows, independent of polynomial Euclid.
    return [([0]*i+f[::-1]+[0]*(n-1-i)) for i in range(n)]+[([0]*i+g[::-1]+[0]*(m-1-i)) for i in range(m)]

# The two actual real quadratic roots are handled by the same exact field.
class K:
    def __init__(self,a=0,b=0): self.a,self.b=F(a),F(b)
    def __add__(self,o):
        if not isinstance(o,K):o=K(o)
        return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o):return self+-cast(o)
    def __rsub__(self,o):return cast(o)+-self
    def __mul__(self,o):
        o=cast(o);a,b,c,d=self.a,self.b,o.a,o.b
        return K(a*c-b*d,a*d+b*c+F(7,3)*b*d)
    __rmul__=__mul__
    def __eq__(self,o):o=cast(o);return (self.a,self.b)==(o.a,o.b)
    def __truediv__(self,o):
        o=cast(o); inv=K(o.a+F(7,3)*o.b,-o.b)
        norm=(o*inv)
        assert norm.b==0 and norm.a
        return self*inv*F(1,norm.a)
    def __rtruediv__(self,o):return cast(o)/self
    def __pow__(self,n):
        r=K(1)
        for _ in range(n):r=r*self
        return r
def cast(o):return o if isinstance(o,K) else K(o)
def kp(*roots):
    p=[K(1)]
    for x in roots:
        f=[K(0)]*(len(p)+1)
        for i,z in enumerate(p): f[i]-=x*z;f[i+1]+=z
        p=f
    return p

r=K(0,1); one=K(1); t=3*(one+r)/5
assert 3*r*r-7*r+3==0
A=(one,r,t)
q4=kp(K(0),*A); phi4=J(kp(K(0),one,r))
samples=[]; weights=[]
for a in A:
    if direct:
        P=EV(J(J(q4)),a)/EV(phi4,a)
        other=[b for b in A if b!=a]
        weight=prod(-b/(a-b) for b in other)
    else:
        phi=a**4/4-(one+r)*a**3/3+r*a*a/2
        JJ=a**6/30-(one+r+t)*a**5/20+(r+t+r*t)*a**4/12-r*t*a**3/6
        P=JJ/phi
        h=kp(*(b for b in A if b!=a));weight=h[0]/EV(h,a)
    samples.append(P);weights.append(weight)
assert tuple(samples)==((6*r-28)/25,(84-178*r)/75,-1326*r/875)
assert tuple(weights)==(27-12*r,12*r-1,K(-25))
assert sum(x*y for x,y in zip(samples,weights))==78*r/175
assert 78*r/175!=0
N=0
for a,b in product(map(F,('-2','-1/3','1/9','1/3','2/3','1')),
                   map(F,('-5/3','-1/2','1/5','2/5','4/9','1','2'))):
    dd=a*a+b*b-4*a*b
    if a==b or not dd:continue
    c=-a*b*(a+b)/dd
    if c in (0,a,b):continue
    if not all(EV(D,x) for x in (a,b,c)):continue
    build(a,b,direct);N+=1
a,b=F(1,3),F(4,9)
c,g7,g5,Q,L=build(a,b,direct)
assert c==F(28,69) and len(g7)==8 and len(g5)==6
assert all((x!=0) for x in (g7[-1],g5[-1]))
if not direct: assert gcd(g7,g5)==C(1)
samples=[]
for p in (101,1009,1237):
    f,g=reduce_poly(g7,p),reduce_poly(g5,p)
    assert f[-1] and g[-1]
    d=det_mod(sylv(f,g,7,5),p)
    assert d
    samples.append((p,f[-1],g[-1],d))
if direct: assert gcd(g7,g5)==C(1)
print(f"guarded exact primitive and fourth raw diagonal controls = {N}")
print("exceptional zero fibre 3r^2−7r+3: exact quadratic-field h2(0)=78r/175, both roots")
print(f"fixed rational sample a={a}, b={b}, c={c}; degrees 7/5, rational gcd 1")
print("Sylvester receipts (prime, lead7, lead5, determinant) = "+str(samples))
print("Nonzero padded resultant certified only as a necessary two-clock locus; no chart exclusion.")
