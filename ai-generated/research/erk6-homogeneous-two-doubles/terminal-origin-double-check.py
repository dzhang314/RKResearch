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

def rf(v):return s.Poly(v.norm().numer.as_expr(),s.Symbol('x'),domain='QQ')
def gcd(a,b):return s.gcd(a,b).monic()
cases=((-1,-2,ell),(-2,-1,ell),(ell,-1,-2))
for (lam,eta,nu),wanted in zip(cases,[(30,26),(30,26),(30,28)]):
    t=-E(lam)/xx
    H=xx*(xx-a)*(xx-b)/(a*G*E(eta)*E(nu))
    J4=(-1/E(eta)-1/E(nu)-H*b/(xx*(xx-b)))*xx*(xx-a)/a
    E5=b/(G*a)+J4/(H*G)+WxB/(V*H)+(t*mx*(1-xx)-mx)/V-6
    C111=a*b*xx*G*WxB+xx*xx*V*(a*J4+b*H)-E(1)/48
    q,r=rf(E5),rf(C111)
    assert (q.degree(),r.degree())==wanted and gcd(q,r).degree()==0
    print(4,lam,wanted,1)

def res(A,B,C,D,E,F):
    return (A*F-C*D)**2-(A*E-B*D)*(B*F-C*E)
from itertools import permutations
for lam,eta,nu in permutations((-1,-2,ell)):
    t=-E(lam)/xx; G=-xx*(xx-a)/(a*E(eta)); J4=WaB/mb
    C=t/(720*G*a); Q=(mb,-WxB,C)
    E5=(720*G*a*mb*(1-b),xx/(G*a)+720*G*a*V/t-6,J4/G)
    F=(a*b*xx*mb*G,xx*xx*V*G*a+xx*xx*b*C-E(1)/48,a*b*xx*C*J4)
    q,r=rf(res(*Q,*E5)),rf(res(*Q,*F))
    wanted=(42,42) if lam==ell else (38,34)
    X=s.Symbol('x'); expected=(10*X*X-12*X+3)**2 if lam!=ell and eta!=ell else X**0
    assert (q.degree(),r.degree())==wanted
    assert gcd(q,r)==s.Poly(expected,X,domain='QQ').monic()
    print(3,lam,eta,wanted,s.factor(gcd(q,r).as_expr()))
# Execute in the same Python namespace after the stage34 checker.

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
X=s.Symbol('x')
def nn(v):return s.Poly(v.norm().numer.as_expr(),X,domain='QQ').primitive()[1]
H=WaB/mb
C=1/(720*H*xx)
cases=((-1,-2,ell),(-2,-1,ell),(ell,-1,-2))
for (lam,eta,nu),degrees in zip(cases,[(58,62),(52,54),(102,100)]):
    t=-E(lam)/xx;K0=t*C;sl=E(eta)+E(nu)
    p=[-(xx-a)*K0*K0/mb,(xx-a)*K0*WxB/mb,sl*K0*H,(xx-b)*WxA,-(xx-b)*ma]
    eq=[-K0*K0/mb,K0*(H*a/xx+WxB/mb),-6*K0*H,WxA+t*H*mb*(1-b),-ma]
    q=[-xx*xx*b*K0*K0/mb,a*b*xx*H*K0+xx*xx*b*K0*WxB/mb,-E(1)/48,xx*xx*a*WxA+a*b*xx*H*mb,-xx*xx*a*ma]
    E3=trim([v-w/(xx-b) for v,w in zip(eq,p)])
    F3=trim([v-a*xx*xx*w/(xx-b) for v,w in zip(q,p)])
    r5=1-(1-xx)*t
    O=[r5*(2*b-1)*K0,r5*((2*xx-1)*V+(2*a-1)*WxA)-t*W00,-r5*(2*a-1)*ma]
    aa=nn(res(E3,O));bb=nn(res(F3,O))
    gcd=s.gcd(aa,bb).monic()
    expected=(60*X**3-110*X**2+60*X-9)**4 if lam==ell else X**0
    assert (aa.degree(),bb.degree())==degrees
    assert gcd==s.Poly(expected,X,domain='QQ').monic()
    print(2,lam,degrees,s.factor(gcd.as_expr()),flush=True)
