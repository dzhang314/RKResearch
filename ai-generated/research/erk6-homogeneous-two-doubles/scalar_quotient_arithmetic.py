"""Exact quotient arithmetic for the six-stage two-double scalar checks."""
from sympy import Poly, QQ, Symbol
from sympy.polys.fields import field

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

def nonzero_singleton_pairs():
    """The pair moments when the two roots other than x and zero are singletons."""
    L=lambda t:-(J(a)**2)*(t-b)/(a-b)-(J(b)**2)*(t-a)/(b-a)
    WaB=ma*mb+(L(a)+L(b))/(2*Na*Nb)
    WxA=mx*ma+(L(xx)+L(a))/(2*Nxx*Na)
    WxB=mx*mb+(L(xx)+L(b))/(2*Nxx*Nb)
    V=(mx*mx+L(xx)/(Nxx*Nxx))/2
    W00=(m0*m0+L(0)/(N0*N0))/2
    return L,WaB,WxA,WxB,V,W00

def primitive_norm_numerator(f):
    return Poly(f.norm().numer.as_expr(),Symbol("x"),domain="QQ").primitive()[1]

def cubic_norm(P,h):
    """Determinant of multiplying by P modulo u^3 + h[2]u^2 + h[1]u + h[0]."""
    def times_u(q):
        return [-q[2]*h[0],q[0]-q[2]*h[1],q[1]-q[2]*h[2]]
    u,v,w=P
    x,y,z=times_u(P)
    a,b,c=times_u([x,y,z])
    return u*(y*c-b*z)-x*(v*c-b*w)+a*(v*z-y*w)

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
def polynomial_resultant(p,q):
    m,n=len(p)-1,len(q)-1
    if n==0:return q[0]**m
    r=remainder(p,q)
    if not r:return E(0)
    return ((-1)**(m*n))*q[-1]**(m+1-len(r))*polynomial_resultant(q,r)
