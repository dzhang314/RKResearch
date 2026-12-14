from sympy.polys.fields import field
from sympy import QQ, factor, factor_list
import sympy as s
K,x=field('x',QQ)
D=10*x*x-12*x+3;S=(12*x*x-15*x+4)/D;T=(15*x*x-20*x+6)/(5*D)
class E:
    def __init__(self,a=0,b=0):self.a,self.b=K(a),K(b)
    @staticmethod
    def cv(a):return a if type(a)==E else E(a)
    def __add__(a,b):
        b=E.cv(b);return E(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return E(-a.a,-a.b)
    def __sub__(a,b):return a+-E.cv(b)
    def __rsub__(a,b):return E.cv(b)+-a
    def __mul__(a,b):
        b=E.cv(b);return E(a.a*b.a-T*a.b*b.b,a.a*b.b+a.b*b.a+S*a.b*b.b)
    __rmul__=__mul__
    def norm(a):return a.a*a.a+S*a.a*a.b+T*a.b*a.b
    def inv(a):
        n=a.norm();return E((a.a+S*a.b)/n,-a.b/n)
    def __truediv__(a,b):return a*E.cv(b).inv()
    def __rtruediv__(a,b):return E.cv(b)*a.inv()
    def __pow__(a,n):
        r=E(1)
        for i in range(n):r=r*a
        return r
xx=E(x);a=E(0,1);b=E(S,-1);ss=E(x+S)
J=lambda t:E(1)/4-(ss-t)/3+(6*(ss-1)/5-ss*t+t*t)/2
J0=(3-2*ss)/60
N0=-xx*a*b;Nxx=xx*(xx-a)*(xx-b);Na=a*(a-xx)*(a-b);Nb=b*(b-xx)*(b-a)
ma=J(a)/Na;mb=J(b)/Nb;mx=J(xx)/Nxx;m0=J0/N0
L=lambda t:-(J(a)**2)*(t-b)/(a-b)-(J(b)**2)*(t-a)/(b-a)
WaB=ma*mb+(L(a)+L(b))/(2*Na*Nb)
WxA=mx*ma+(L(xx)+L(a))/(2*Nxx*Na)
WxB=mx*mb+(L(xx)+L(b))/(2*Nxx*Nb)
V=(mx*mx+L(xx)/(Nxx*Nxx))/2
W00=(m0*m0+L(0)/(N0*N0))/2
# use s = x+S and all the paid RHS
ell=6*(x+S)-11
G=WaB/mb

W0A=m0*ma+(L(0)+L(a))/(2*N0*Na)
W0B=m0*mb+(L(0)+L(b))/(2*N0*Nb)
W0X=m0*mx+(L(0)+L(xx))/(2*N0*Nxx)
X=s.Symbol('x')
def nf(f):return s.Poly(f.norm().numer.as_expr(),X,domain='QQ').primitive()[1]

# Zero penultimate weight.

U=s.Poly(30*X**4-120*X**3+146*X**2-66*X+9,X,domain='QQ')
T0=W0A-ma*a
H=WaB/mb
G=a-W0A/ma; J4=b-H-W0B/mb
F=xx*a*G*(mb*H*b+xx*(WxA-ma*G))+(WxB-mb*J4)*b*xx*(xx*J4+a*H)-E(1)/48
for z,deg in zip((T0,F),((14,14),(20,16))):
  v=z.norm()
  p=s.Poly(v.numer.as_expr(),X,domain='QQ')
  q=s.Poly(v.denom.as_expr(),X,domain='QQ')
  assert (p.degree(),q.degree())==deg
  assert s.gcd(U,p).degree()==s.gcd(U,q).degree()==0
  print("zero weight",deg,1,flush=True)

# Nonzero weight, first x at stage 4.
for (eta,nu),deg in zip(((-1,-2),(-1,ell),(-2,ell)),[(30,28),(38,26),(38,26)]):
    G=WaB/mb
    H=xx*(xx-a)*(xx-b)/(a*G*E(eta)*E(nu))
    J4=(-1/E(eta)-1/E(nu)-H*b/(xx*(xx-b)))*xx*(xx-a)/a
    Vb=W0B-mb*(b-G)
    Vx=W0X-m0+W00+ma*a+mb*(b-G)
    E5=Vx*H*(b/(G*a)+J4/(H*G)+720*H*G*a*mx*(1-xx)-6)+Vb
    T111=a*b*xx*G*(mb*(1-b)-Vb)+xx*xx*V*(a*J4+b*H)-E(1)/48
    P=[nf(E5),nf(T111)]
    assert tuple(p.degree() for p in P)==deg and s.gcd(*P).degree()==0
    print("stage 4",eta,nu,deg,1,flush=True)

# Nonzero weight, first x at stage 3.


def nz(a):return bool(a.a) or bool(a.b)
def trim(p):
    while p and not nz(p[-1]):p.pop()
    return p
def remainder(p,q):
    p=p[:]
    while len(p)>=len(q):
        c=p[-1]/q[-1];r=len(p)-len(q)
        for i,w in enumerate(q):p[i+r]=p[i+r]-c*w
        trim(p)
    return p
def res(p,q):
    m,n=len(p)-1,len(q)-1
    if n==0:return q[0]**m
    r=remainder(p,q)
    if not r:return E(0)
    return ((-1)**(m*n))*q[-1]**(m+1-len(r))*res(q,r)


def plus(A,B):
    A=A+[E(0)]*max(0,len(B)-len(A));B=B+[E(0)]*max(0,len(A)-len(B))
    return [a+b for a,b in zip(A,B)]
def mul(A,B):
    C=[E(0) for _ in range(len(A)+len(B)-1)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]=C[i+j]+a*b
    return C
def scale(A,t):return [a*t for a in A]
for eta,nu,rho in ((-1,-2,ell),(-2,-1,ell),(ell,-1,-2)):
    G=-xx*(xx-a)/(a*E(eta)); J4=WaB/mb
    Vb=[W0B-mb*(b-J4),mb]
    Vx=[W0X-m0+W00+ma*a+mb*(b-J4),-mb]
    Lb=[WxB,-mb]
    P=plus(scale([E(0),E(0)]+mul(Vb,Lb),720*G*a*xx),
           plus(scale(Vx,xx-b),[E(0)]+scale(Vb,E(nu)+E(rho))))
    E5=plus(mul(Vb,[J4/G,xx/(G*a)-6,720*G*a*mb*(1-b)]),Vx)
    F=plus(scale(mul(Lb,[a*J4,xx]),b*xx),[a*xx*xx*G*V-E(1)/48,a*b*xx*G*mb])
    q,r=nf(res(trim(P),F)),nf(res(trim(E5),F))
    deg=(116,100) if eta==ell else (96,82)
    paid=X**4*(10*X*X-12*X+3)**(12 if eta==ell else 7)
    assert (q.degree(),r.degree())==deg
    assert s.gcd(q,r).monic()==s.Poly(paid,X,domain='QQ').monic()
    print("stage 3",eta,deg,s.factor(s.gcd(q,r).as_expr()),flush=True)

# Nonzero weight, first x at stage 2.

h0=E.cv(1)/(720*xx*xx)
H=WaB/mb
A=ma*(1-a)-WaB
B=mb*(1-b)
f0=W0A-ma*a
v0=W0B-mb*(b-H)
# Monic infinity-tail cubic in k = x*b5, distinct notation P.
P=[6*ss*xx-12*ss-12*xx+22,30*ss*xx-18*ss-54*xx+35,14-6*ss-6*xx]
class R:
    def __init__(self,a=0):
        self.a=a if type(a)==list else [E.cv(a),E.cv(0),E.cv(0)]
    @staticmethod
    def cv(q):return q if type(q)==R else R(q)
    def __add__(a,b):return R([u+v for u,v in zip(a.a,R.cv(b).a)])
    __radd__=__add__
    def __neg__(a):return R([-v for v in a.a])
    def __sub__(a,b):return a+-R.cv(b)
    def __rsub__(a,b):return R.cv(b)+-a
    def __mul__(a,b):
        q=[E.cv(0)]*5
        for i,v in enumerate(a.a):
            for j,w in enumerate(R.cv(b).a):q[i+j]=q[i+j]+v*w
        for i in (4,3):
            for j,p in enumerate(P):q[i-3+j]=q[i-3+j]-q[i]*p
        return R(q[:3])
    __rmul__=__mul__
    def nm(a):
        k=R([E.cv(0),E.cv(1),E.cv(0)])
        b=k*a;c=k*b
        u,v,w=a.a;x,y,z=b.a;j,k,l=c.a
        return u*(y*l-k*z)-x*(v*l-k*w)+j*(v*z-y*w)
k=R([E.cv(0),E.cv(1),E.cv(0)])
S0=a+b
C0=-b*(1-b)*v0+a*b*H*B/xx-E.cv(1)/(48*xx*xx)
G1=R(a*A+a*b*WaB/xx)+k*E.cv(H*B*S0/xx)
V1=R(b*(1-b)-H*a*(xx-a)/xx)
Z1=R(C0)+(k*E.cv(6*(xx-S0)-3+ell)-k*k)*h0

d0=(xx-a)*(xx-b)
G2=k*(R((xx-b)*A)+k*E.cv(H*B))-R(d0*ma)
V2=k*E.cv((xx-a)*B/mb)-R(d0)
Z2=-k*E.cv((xx-a)*B*v0/mb)-R(d0*(W00+f0))-(k*k*k+k*k*E.cv(3-ell)+k*E.cv(2-3*ell))*h0
d=G1*V2-V1*G2
gN=V1*Z2-V2*Z1;vN=G2*Z1-G1*Z2
R1=gN*vN-d*d*k*E.cv(h0/H)
R2=gN*gN*ma+vN*vN*E.cv(1/mb)+d*((R(f0)+k*E.cv(H*B/xx))*gN+vN*E.cv(H*a/xx-v0/mb))-(d*d*k)*E.cv(6*h0)
p,q=nf(R1.nm()),nf(R2.nm())
assert (p.degree(),q.degree())==(204,204)
g=s.gcd(p,q).monic()
assert g==s.Poly((X-1)**8,X,domain='QQ')
print("stage 2",(204,204),g.as_expr(),flush=True)
