"""Exact primitive, short-field and degree-72 transfer replay."""
from flint import fmpq_poly as Q,nmod_poly
import sympy as S
from derive import TICKET as D
GC=(-1,20,-120,300,-330,132)
FC=(1,-14,56,-84,42)
def cv(p):return [int(x)for x in p]
def ev(L,x):
    a=0
    for c in reversed(L):a=a*x+c
    return a
def coef(raw):
    t={}
    for (i,j,k),z in raw:
        assert not i
        t.setdefault(j,{})[k]=int(z)
    return [Q([t.get(j,{}).get(i,0)for i in range(max(t.get(j,{}),default=0)+1)])
            for j in range(max(t)+1)]
T1,T2=map(coef,(D['T1'],D['T2']))
J=lambda x:x*(1-x)
def derived(r,p,q):
    g=lambda z:ev(GC,z);f=lambda z:ev(FC,z)
    e=2*r/3
    L=lambda x:x**4/4-(p+r)*x**3/3+r*p*x*x/2
    a=g(p);b=g(q)
    assert a and b and p!=q and p and q and p!=r and q!=r
    ap=L(p)/a;bq=L(q)/b
    assert ap!=bq
    u=(q*bq-p*ap)/(bq-ap)
    assert u and u!=1 and 2*u!=1
    ep=(r-e)/(f(e)/g(e)-f(r)/g(r));c=e+ep*f(e)/g(e)
    N=lambda x:(x-c)*g(x)+ep*f(x)
    assert not N(p) and not N(q)
    assert N(u) and N(0) and N(1) and r!=1
    R=J(r)**2*(J(r)/3-J(u)/2)
    t=J(u)**2/(6*N(u))+R/((1-r)*u*g(r))*(g(u)/N(u)-g(0)/N(0))
    return u,t

class E:
    __slots__=('p','P')
    def __init__(self,p,P):
        self.P=P;self.p=p%P if isinstance(p,Q)else Q([p])%P
    def cv(s,a):return a if isinstance(a,E) else E(a,s.P)
    def __bool__(s):return bool(s.p)
    def __eq__(s,a):return s.p==s.cv(a).p
    def __add__(s,a):return E(s.p+s.cv(a).p,s.P)
    __radd__=__add__
    def __neg__(s):return E(-s.p,s.P)
    def __sub__(s,a):return s+-s.cv(a)
    def __rsub__(s,a):return s.cv(a)+-s
    def __mul__(s,a):return E(s.p*s.cv(a).p,s.P)
    __rmul__=__mul__
    def inv(s):
        assert s.p
        g,h,_=s.p.xgcd(s.P)
        assert g.degree()==0
        return E(h/g[0],s.P)
    def __truediv__(s,a):return s*s.cv(a).inv()
    def __rtruediv__(s,a):return s.cv(a)*s.inv()
    def __pow__(s,n):
        z=E(1,s.P)
        for _ in range(n):z*=s
        return z
    def __repr__(s):return str(s.p)
def trim(A):
    while A and not A[-1]:A.pop()
    return A
def mon(A):
    return [x/A[-1]for x in A]if A else []
def rem(A,B):
    A=A[:]
    while len(A)>=len(B):
        j=len(A)-len(B);x=A[-1]
        for i,z in enumerate(B):A[i+j]-=x*z
        trim(A)
    return A
def gg(A,B,P):
    A=mon(trim([E(x,P)for x in A]));B=mon(trim([E(x,P)for x in B]))
    while B:A,B=B,mon(rem(A,B))
    return A


for name,pp in D['P']:
    P=Q(cv(pp));r=E(Q([0,1]),P)
    p,q=((2*r/3,9*r/8)if name=='p=e' else (7*r/5,2*r/3))
    u,z=derived(r,p,q)
    assert z
    print(name, 'exact degree-12 field third trace is nonzero.')
collisions=[]
for pp,_ in D['R']:
    P=Q(cv(pp))
    if P.degree()==72:continue
    r=E(Q([0,1]),P)
    gg0=gg(T1,T2,P)
    assert len(gg0)==2
    p=-gg0[0];q=r*(3*p-5*r)/(2*p-4*r)
    assert p==q
    if p==r:collisions.append(1)
    else:
        assert 2*p==5*r
        collisions.append(2)
assert sorted(collisions)==[1,2]
print('Two exact short-field linear gcds force p=q=r or p=q=5r/2.')

P72=[int(x)for f,n in D['R']if len(f)==73 for x in f]
for prime,r0,p0,q0,u0,expect in ((29,23,26,22,14,20),(37,4,5,28,33,31)):
    assert S.isprime(prime)
    P=nmod_poly(P72,prime)
    assert P.degree()==72 and not P(r0) and P.derivative()(r0)
    def loc(poly):
        v=0
        for z in reversed(poly.coeffs()):
            v=(v*r0+int(z.numer())*pow(int(z.denom()),-1,prime))%prime
        return v
    A,B=[nmod_poly([loc(z)for z in h],prime)for h in (T1,T2)]
    x=nmod_poly([0,1],prime)
    assert (A.degree(),B.degree())==(4,4) and A.gcd(B)==x-p0
    r,p=x(r0),x(p0)
    assert 2*p-4*r
    q=r*(3*p-5*r)/(2*p-4*r)
    assert int(q)==q0
    e=2*r/3
    assert len(set(map(int,[0,1,r,e,p,q])))==6
    assert all(ev(GC,z) for z in [e,r,p,q])
    assert ev(FC,e)/ev(GC,e)!=ev(FC,r)/ev(GC,r)
    u,z=derived(r,p,q)
    assert int(u)==u0 and int(z)==expect
    print('Degree-72 good place',prime,': exact third-moment residue',expect)

Y,p,q,r=S.symbols('Y p q r')
e=2*r/3
b=Y*(Y-r)
f=(Y-p)*b
P=S.integrate(f,Y);Q0=S.integrate(Y*f,Y)
assert S.expand(P.subs(Y,p)*Q0.subs(Y,q)-P.subs(Y,q)*Q0.subs(Y,p)
                +p**3*q**2*(p-q)**2*(2*p*q-3*p*r-4*q*r+5*r*r)/120)==0
B=Y*(Y-r)*(Y-r/2)
assert S.expand(S.diff(Y**2*(Y-r)**2/4,Y)-B)==0
A3=lambda f:S.Poly(f,Y).nth(3)*r**4/36+r*r/(2*e)*f.subs(Y,e)
assert S.cancel(A3(b)+r**3/6)==0
assert S.cancel(A3((Y-e)*b)-r**4/36)==0
assert S.cancel(A3(B))==0
assert S.expand(P.subs(Y,p)-p**3*(2*r-p)/12)==0
assert S.expand(P.subs(p,2*r)-Y**2*(Y-2*r)**2/4)==0
print('True missing r primitive, strict-positive paired kernel, and exact first-two Möbius factor.')
