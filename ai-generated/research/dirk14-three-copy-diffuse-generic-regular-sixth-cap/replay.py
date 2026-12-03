#!/usr/bin/env python3
# Requires python-flint 0.9 or compatible exact multivariate rational arithmetic.
from math import isqrt
from flint import fmpq_mpoly_ctx,fmpq
ctx=fmpq_mpoly_ctx.get(('r','t','u'),ordering='degrevlex')
pr,pt,pu=ctx.gens()
p1=ctx.constant(1);p0=ctx.constant(0)
class K:
    __slots__=("n","d")
    def __init__(self,n=0,d=1,red=True):
        if isinstance(n,K):self.n,self.d=n.n,n.d;return
        if isinstance(n,(int,fmpq)):n=ctx.constant(n)
        if isinstance(d,(int,fmpq)):d=ctx.constant(d)
        assert d
        if not n:self.n,self.d=p0,p1;return
        if red and not d.is_constant():
            g=n.gcd(d)
            if not g.is_constant():n=n/g;d=d/g
        c=d.leading_coefficient()
        if c!=1:n=n/c;d=d/c
        self.n,self.d=n,d
    def __add__(a,b):
        if not isinstance(b,K):return a+K(b)
        if not a.n:return b
        if not b.n:return a
        if a.d==b.d:return K(a.n+b.n,a.d)
        h=a.d.gcd(b.d)
        d1=a.d/h;d2=b.d/h
        return K(a.n*d2+b.n*d1,a.d*d2)
    __radd__=__add__
    def __neg__(a):return K(-a.n,a.d,False)
    def __sub__(a,b):return a+-K(b)
    def __rsub__(a,b):return K(b)+-a
    def __mul__(a,b):
        if not isinstance(b,K):return a*K(b)
        if not a.n or not b.n:return Z
        g=a.n.gcd(b.d);h=b.n.gcd(a.d)
        return K((a.n/g)*(b.n/h),(a.d/h)*(b.d/g),False)
    __rmul__=__mul__
    def __invert__(a):return K(a.d,a.n,False)
    def __truediv__(a,b):return a*(~K(b))
    def __rtruediv__(a,b):return K(b)*(~a)
    def __bool__(a):return bool(a.n)
    def __pow__(a,j):
        if j<0:return (~a)**(-j)
        return K(a.n**j,a.d**j,False)
    def __eq__(a,b):
        b=K(b)
        return a.n==b.n and a.d==b.d
    def __repr__(a):return f'({a.n})/({a.d})'
Z,O=K(0),K(1)
r,t,u=map(K,(pr,pt,pu))
def add(A,B):
    T=[A[i]+B[i] if i<len(A) and i<len(B) else A[i] if i<len(A) else B[i] for i in range(max(len(A),len(B)))]
    return trim(T)
def sc(A,c):
    return trim([c*a for a in A])
def sub(A,B):return add(A,sc(B,-1))
def mul(A,B):
    if not A or not B:return []
    T=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            T[i+j]=T[i+j]+a*b
    return trim(T)
def trim(A):
    while A and not A[-1]:A.pop()
    return A
def val(A,z):
    x=0
    for a in reversed(A):x=x*z+a
    return x
def J(A):return [0]+[fmpq(a,i+1) if isinstance(a,int) else a/(i+1) for i,a in enumerate(A)]
def sh(A):
    return [0]+A
def dz(A):return [j*A[j]for j in range(1,len(A))]
def hull(xs):
    T=[1]
    for x in xs:T=mul(T,[-x,1])
    return T
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def lit(xs,targets):
    out=[]
    for i,x in enumerate(xs):
        p=hull(xs[:i]+xs[i+1:])
        out=add(out,sc(p,targets[i]/val(p,x)))
    return out
def taps(xs,targets):
    out=[]
    for i,x in enumerate(xs):
        p=hull(xs[:i]+xs[i+1:])
        out.append(dot(p,targets)/val(p,x))
    return out
def divmonic(A,x): # divide by Y-x, assert empty remainder
    T=list(A)
    out=[0]*(len(A)-1)
    for i in range(len(A)-1,0,-1):
        out[i-1]=T[i]
        T[i-1]=T[i-1]+x*T[i]
    assert not T[0]
    return trim(out)

a=(r**3/6-t)/(r-1);b=(r**3/3-r*r/2+t)/(r*(r-1))
R0=[r-a-b,a,b]
d3K=lit([O,r],[3*O/2,(a+b*r**3-r**4/4)/t])
m0K=lit([O,r],[O/2,a/(6*t)+b])
pK=lit([Z,O,r],[Z,O/6,t])
F3=hull([Z,O,r])
Fu=val(F3,u);cf=val(J(F3),u)/Fu;tf=(val(d3K,u)-1-r)/Fu
P3=val(pK,u)
lc=tf
lb=pK[2]-val(m0K,u)+cf-tf*P3
la=val(J(pK),u)-cf*P3
l=lb/lc;c=la/lc
probe=(fmpq(3,2),fmpq(1,6),fmpq(2))
disc=lb**2-4*lc*la
disc0=disc.n(*probe)/disc.d(*probe)
assert disc0==fmpq(4889,2304) and isqrt(4889)**2!=4889
print("Original third quadratic, generic irreducibility from rational nonsquare specialization.")

class E:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        if isinstance(a,E):self.a,self.b=a.a,a.b
        else:self.a,self.b=K(a),K(b)
    def __add__(a,b):
        if not isinstance(b,E):b=E(b)
        return E(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return E(-a.a,-a.b)
    def __sub__(a,b):return a+-E(b)
    def __rsub__(a,b):return E(b)+-a
    def __mul__(a,b):
        if not isinstance(b,E):b=E(b)
        if not a.b:return E(a.a*b.a,a.a*b.b)
        if not b.b:return E(a.a*b.a,a.b*b.a)
        p=a.b*b.b
        return E(a.a*b.a-c*p,a.a*b.b+a.b*b.a-l*p)
    __rmul__=__mul__
    def __invert__(a):
        if not a.b:return E(~a.a)
        A=a.a-a.b*l
        N=a.a*A+c*a.b*a.b
        return E(A/N,-a.b/N)
    def __truediv__(a,b):return a*(~E(b))
    def __rtruediv__(a,b):return E(b)*(~a)
    def __bool__(a):return bool(a.a) or bool(a.b)
    def __pow__(a,j):
        if j<0:return (~a)**(-j)
        x=E(1)
        while j:
            if j&1:x=x*a
            j>>=1
            if j:a=a*a
        return x
    def __eq__(a,b):
        b=E(b)
        return a.a==b.a and a.b==b.b
    def __repr__(a):return f'{a.a} + k*{a.b}'
r,t,u,a,b=map(E,(r,t,u,a,b))
R0=list(map(E,R0))
z0,o=E(0),E(1)
g=E(0,1)
d3=list(map(E,d3K));m0=list(map(E,m0K))
xs=[z0,o,r,u];gs=[z0,o/6,t,g]
R1=taps(xs,[u,u*u/2,u**3/3+g,u**4/4+g*val(d3,u)])
assert dot(R1,gs)==g*val(m0,u)
d4=lit(xs[1:],[9*o/5,(a+b*r**4-r**5/5)/t,(dot(R1,[x**4 for x in xs])-u**5/5)/g])
m1=lit(xs[1:],[o/2,a/(6*t)+r*b,dot(R1,[x*y for x,y in zip(xs,gs)])/g])
F4=hull(xs)
p=lit(xs,gs)
def SC(f,extra=None):
    T=[]
    for a,D in zip(f,[[],[],[o],d3,d4,extra or []]):
        T=add(T,sc(D,a))
    return T
def Jstar(f):
    return sub(J(sh(f)),sh(J(f)))
def Tstar(f,extra=None):
    return sub(SC(sh(f),extra),sh(SC(f,extra)))
J0=Jstar(p)
S0=add(sub(Tstar(p),m1),sh(m0))
B2=SC(F4)
P0=mul(J(p),mul(S0,S0))
P1=mul(mul(J0,S0),sub(SC(p),m0))
PF=sub(mul(J(F4),S0),mul(J0,B2))
PC=add(J0,mul(S0,p))
E4=sub(mul(F4,sub(P0,P1)),mul(PF,PC))
E4=divmonic(divmonic(divmonic(divmonic(E4,z0),z0),z0),z0)
for x in (o,r,u):E4=divmonic(divmonic(E4,x),x)
assert len(E4)==3
A,B,C=E4[2],E4[1],E4[0]
assert B*B==4*A*C
print("The divided original fourth eliminant is an exact degree-two square.")
v=-B/(2*A)
gv=-val(J0,v)/val(S0,v)

xx=xs+[v];gg=gs+[gv]
values=[v,v*v/2,v**3/3+gv,v**4/4+gv*val(d3,v),v**5/5+gv*val(d4,v)]
T=taps(xx,values)
assert dot(T,gg)==gv*val(m0,v)
assert dot(T,[x*h for x,h in zip(xx,gg)])==gv*val(m1,v)
D5=lit(xx[1:],[2*o,(dot(R0,[x**5 for x in xs])-r**6/6)/t,
                   (dot(R1,[x**5 for x in xs])-u**6/6)/g,
                   (dot(T,[x**5 for x in xx])-v**6/6)/gv])
M2=lit(xx[1:],[o/2,dot(R0,[x*x*h for x,h in zip(xs,gs)])/t,
                   dot(R1,[x*x*h for x,h in zip(xs,gs)])/g,
                   dot(T,[x*x*h for x,h in zip(xx,gg)])/gv])
P=lit(xx,gg)
Q=lit(xx,[x*h for x,h in zip(xx,gg)])
J0,J1=Jstar(P),Jstar(Q)
S0=add(sub(Tstar(P,D5),m1),sh(m0))
S1=add(sub(Tstar(Q,D5),M2),sh(m1))
Delta=sub(mul(J0,S1),mul(J1,S0))
for x in (z0,z0,z0,o,r,u,v,v,v):Delta=divmonic(Delta,x)
assert len(Delta)==1 and Delta[0]
alpha=P[4]
rho=M2[3]-m1[2]
assert Delta[0]==alpha*rho/30
print("The two original raw sixth equations have exact determinant alpha*rho*z^3(z-1)(z-r)(z-u)(z-v)^3/30.")

# No norm or conjugate-row nonvanishing is needed on the actual real branch.
# In the identity A*g = rho*theta, the normalized theta coefficients have
# denominators dividing a product of only the actual guarded third pivot
# and earlier literal separations.
theta=A*g/rho
D10=(pr**3*(pr-2)*(pu-1)+(12*pr*pt-6*pt)*(pu-pr))
assert K(D10)==12*K(pt)*(K(pr)-1)*tf*Fu
only=pt*pr**2*(pr-1)**3*(pu-1)*(pr-pu)*D10**2
for a in (theta.a,theta.b):
    q,r0=divmod(only,a.d)
    assert not r0 and q
assert rho*theta==A*g
print("The leading coefficient uses only live physical guards: A*g_u = rho*theta with finite theta.")
