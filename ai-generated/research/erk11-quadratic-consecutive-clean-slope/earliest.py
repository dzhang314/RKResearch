"""Exact early-denominator-zero replay using a univariate rational-function field."""
from sympy import QQ, Poly
from sympy.polys.fields import field

assert __debug__
K,t=field("t",QQ)
co=K.domain
zero=K(0); one=K(1)
z=[zero,one]
r=y=K(3)/4
th=1-y
v=1-t*y

def trim(a):
    z=list(a)
    while z and not z[-1]:
        z.pop()
    return z
def add(a,b):
    return trim([(a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero)
                 for i in range(max(len(a),len(b)))])
def multiply(a,b):
    x=[zero]*max(0,len(a)+len(b)-1)
    for i,p in enumerate(a):
        for j,q in enumerate(b):
            x[i+j]+=p*q
    return trim(x)
def scale(a,x):
    return trim([i*x for i in a])
def product(*terms):
    z=[one]
    for a in terms:
        z=multiply(z,a)
    return z
def evaluate(a,x):
    u=zero
    for c in reversed(a):
        u=u*x+c
    return u
def integral(a,j=0):
    return sum((z/(i+j+1) for i,z in enumerate(a)),zero)
def primitive(a,j=0):
    return [zero]*(j+1)+[z/(i+j+1) for i,z in enumerate(a)]
def backward(a):
    return add([integral(a)],scale(primitive(a),-1))
def linear(a):
    return [-a,one]
def rem(a,p):
    while len(a)>=len(p):
        l=a[-1]/p[-1]
        a=add(a,[zero]*(len(a)-len(p))+scale(p,-l))
    return a
Y=[one,-one]
Q=add(add(scale(multiply(Y,Y),2*(t-2)),scale(Y,3*y)),[-t*y*y])
H=product(z,linear(r))
W=product(linear(th),linear(one),linear(v),Q,H)
w=[integral(W,j) for j in range(4)]
D=w[0]*w[2]-w[1]**2
S=w[0]*w[3]-w[1]*w[2]
T=w[1]*w[3]-w[2]**2
Dagger=scale(product(linear(th),linear(one),linear(v),[2-y,-2]),-1)
a0,a1=(integral(product(backward(Dagger),Q,H),j) for j in range(2))
assert a0.numer.gcd(a1.numer).degree()==0
u0=D*a1*a1-S*a0*a1+T*a0*a0
assert u0.numer.degree()==8
s=a1/a0
sigma=S/D
tau=T/D
p2=[tau,-sigma,one]
hull=product(Q,z,linear(r),linear(th),linear(one),linear(v),p2)
L=[sum((hull[k]/(k-j) for k in range(j+1,10)),zero) for j in range(9)]
Hprime=[k*hull[k] for k in range(1,10)]
p=[Hprime[0],evaluate(Hprime,r),evaluate(rem(Hprime,p2),s)]
b=[L[0],evaluate(L,r),evaluate(rem(L,p2),s)]
Leg=[[one],[-one,2*one]]
for j in range(1,5):
    Leg.append(scale(add(scale(product([-one,2*one],Leg[-1]),2*j+1),
                         scale(Leg[-2],-j)),one/(j+1)))
def ker(a,b):
    return sum(((2*j+1)*a[j]*b[j] for j in range(6)),zero)
theta0=[p[0] for p in Leg]
thetar=[evaluate(p,r) for p in Leg]
# Only the full diagonal s-kernel is reduced after combining.
q=[zero]
for j,l in enumerate(Leg):
    q=add(q,scale(multiply(l,l),2*j+1))
kss=evaluate(rem(q,p2),s)
k00=K(36); k0r=ker(theta0,thetar); krr=ker(thetar,thetar)
def kxy(coords):
    q=[]
    for j,l in enumerate(Leg):
        q=add(q,scale(l,(2*j+1)*coords[j]))
    return evaluate(rem(q,p2),s)
k0s=kxy(theta0); krs=kxy(thetar)
fr=-evaluate(primitive(Q,2),r)
fs=evaluate(rem(add(scale(primitive(Q,1),r),scale(primitive(Q,2),-1)),p2),s)
U0=p[0]-k00*b[0]; Ur=p[1]-krr*b[1]; Us=p[2]-kss*b[2]
a=U0*Us-k0s**2*b[0]*b[2]
c=U0*Ur-k0r**2*b[0]*b[1]
d=k0r*k0s*b[0]+U0*krs
F=fr**2*b[1]*a+2*fr*fs*b[1]*b[2]*d+fs**2*b[2]*c
assert F.numer.degree()==62
assert F.numer.gcd(u0.numer).degree()==0
print("Exceptional earliest r=y=3/4: zero-slope gcd 1; live slope/square numerator degrees 8 and 62, gcd 1.")
