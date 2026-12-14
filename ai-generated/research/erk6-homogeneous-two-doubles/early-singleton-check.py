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

# x = first nonzero repeated clock, a = removed double, b = singleton.
Jb=J(b); Jx=J(xx)
Lg=lambda t:-J0*J0+(J0*J0-Jb*Jb)*t/b
W0b=m0*mb+(Lg(E(0))+Lg(b))/(2*N0*Nb)
Wxb=mx*mb+(Lg(xx)+Lg(b))/(2*Nxx*Nb)
Wxx=(mx*mx+Lg(xx)/(Nxx*Nxx))/2

# x=r, a=q, b=z, in the quadratic algebra over QQ(x).
X=s.Symbol('x')
def nf(f):
    return s.Poly(f.norm().numer.as_expr(),X,domain='QQ').primitive()[1]
def cubic_norm(P,h):
    """Determinant of multiplying by P modulo u^3 + h[2]u^2 + h[1]u + h[0]."""
    def times_u(q):
        return [-q[2]*h[0],q[0]-q[2]*h[1],q[1]-q[2]*h[2]]
    u,v,w=P
    x,y,z=times_u(P)
    a,b,c=times_u([x,y,z])
    return u*(y*c-b*z)-x*(v*c-b*w)+a*(v*z-y*w)
def h(t):
    return [6*ss*t-12*ss-12*t+22,30*ss*t-18*ss-54*t+35,14-6*ss-6*t]
Uz=W0b/mb
G=b-Uz
r0=-a;rr=xx-a;rz=b-a
M=(E(1)/2-a)**3/6-r0*rz*rr*b*Wxb  # U_z=z by position 2
D=rr*rr*Wxx
P1=nf(W0b-mb*b)
N1=nf(cubic_norm([D*xx*(xx-b),D*a*xx+M,E(0)],h(a)))
assert (P1.degree(),N1.degree())==(10,40) and s.gcd(P1,N1).degree()==0
print("singleton first", (10,40), "gcd 1")

F=r0*rr*rz*mb*xx*G+r0*rr*rr*Wxx*xx+(Wxb-mb*G)*(r0*rz*rr*Uz+rr*rr*rz*G)
P2=nf(F-(E(1)/2-a)**3/6)
Wqa=(ma*ma+Lg(a)/(Na*Na))/2
Wqb=ma*mb+(Lg(a)+Lg(b))/(2*Na*Nb)
r0=-xx;rq=a-xx;rz=b-xx
M=(E(1)/2-xx)**3/6-r0*rz*rq*Uz*Wqb
D=rq*rq*Wqa
U=D*xx*a+M; V=D*a*(a-xx)
gamma,beta,alpha=h(xx)
Q=[G*xx*U*beta-V*(b*(xx-b)+G*xx*alpha),G*xx*(U*alpha-V),G*xx*U]
N2=nf(cubic_norm(Q,h(xx)))
assert (P2.degree(),N2.degree())==(20,100) and s.gcd(P2,N2).degree()==0
print("singleton middle",(20,100),"gcd 1")

# Execute in the same Python namespace after the first/middle-singleton checker.

Wqa=(ma*ma+Lg(a)/(Na*Na))/2
Wqb=ma*mb+(Lg(a)+Lg(b))/(2*Na*Nb)
Uz=W0b/mb
r0=-a;rr=xx-a;rz=b-a
P0=r0*rr*rr*Wxx*xx+Wxb*r0*rz*rr*Uz-(E(1)/2-a)**3/6
P1=r0*rr*rz*mb*xx+Wxb*rr*rr*rz-mb*r0*rz*rr*Uz
P2=-mb*rr*rr*rz
Sg=-P1/P2;Tg=P0/P2
class F:
    def __init__(self,a=0,b=0):self.a,self.b=E.cv(a),E.cv(b)
    @staticmethod
    def cv(q):return q if type(q)==F else F(q)
    def __add__(a,b):
        b=F.cv(b); return F(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return F(-a.a,-a.b)
    def __sub__(a,b):return a+-F.cv(b)
    def __rsub__(a,b):return F.cv(b)+-a
    def __mul__(a,b):
        b=F.cv(b)
        return F(a.a*b.a-Tg*a.b*b.b,a.a*b.b+a.b*b.a+Sg*a.b*b.b)
    __rmul__=__mul__
    def __pow__(a,n):
        q=F(1)
        for _ in range(n):q=q*a
        return q
    def norm(a):return a.a*a.a+Sg*a.a*a.b+Tg*a.b*a.b

J4=F(0,1); H=F(b-Uz)-J4
pr0=-xx; pq=a-xx; pz=b-xx
A=H*E.cv(pr0*pq*pz*mb)+F(pr0*pq*pq*Wqa)
B=(F(Wqb)-H*mb)*(F(pr0*pz*pq*Uz)+H*E.cv(pq*pq*pz))-F((E.cv(1)/2-xx)**3/6)
P0=A*E.cv(a*(a-xx)/xx);P1=A*a+B
N1=cubic_norm([P0,P1,F(0)],[F(t) for t in h(xx)])
p=nf(N1.norm())
assert p.degree()==104
for term,pen,V in ((xx,a,F(Wqb)-H*mb),(a,xx,F(Wxb)-J4*mb)):
    W=V*H*E.cv(-720*(term-pen)*a*(a-xx))
    gamma,beta,alpha=h(term)
    gr,br,ar=h(xx)
    Q=[W**3-F(gamma*gr),W**2*alpha-F(gamma*br),W*beta-F(gamma*ar)]
    R=Q[0]*P1*P1-Q[1]*P1*P0+Q[2]*P0*P0
    q=nf(R.norm())
    degree=148 if term is xx else 140
    paid=1 if term is xx else 50*X**4-120*X**3+105*X**2-40*X+6
    g=s.gcd(p,q).monic()
    assert q.degree()==degree and g==s.Poly(paid,X,domain='QQ').monic()
    print('last singleton','terminal r' if term is xx else 'terminal q',(104,degree),s.factor(g.as_expr()),flush=True)
