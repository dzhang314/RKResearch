
import sympy as S
from fractions import Fraction
from flint import fmpz_poly, fmpq_poly, fmpz, fmpq
X,t,y,w,d,u,v=S.symbols('X t y w d u v')
K=X*(X-S.Rational(1,4))*(X-S.Rational(1,2))
W=66*X**4-132*X**3+84*X**2-18*X+1
sig=S.Rational(-1,9513504)
def integ(p,k=0):return sum(co/S.Rational(ex[0]+k+1)for ex,co in S.Poly(S.expand(p),X).terms())
def IP(p):return sum(co*X**(ex[0]+1)/S.Rational(ex[0]+1)for ex,co in S.Poly(S.expand(p),X).terms())
def f(p,r,k=0):return integ((1-X)*p,r)+sig*S.Poly(S.expand(p),X).nth(11-r)*k
def lam(p,r):return f(K*p,r,1)
def R(p):return S.rem(S.expand(p),W,X)
Q0=S.Matrix([[lam(X**j,r)for j in range(4)]for r in range(4)]).inv()
AA=[sum(q*X**j for j,q in enumerate(Q0*S.Matrix([f(IP(K*X**i),r)for r in range(4)])))for i in range(5)]
def vv(p):
    P=S.Poly(S.expand(p),X);return S.Matrix([P.nth(i) for i in range(4)])
def prim(p,*g):return S.Poly(S.expand(p),*g).clear_denoms()[1].primitive()[1].as_expr()
U=X*X-u*X+v
M=S.Matrix.hstack(*(vv(R(U*X**i))for i in range(4)))
Madj=M.adjugate()
def adj_num(h):
    p=S.Poly(S.expand(h),X)
    rhs=vv(sum(z*AA[e[0]]for e,z in p.terms()))
    return S.Poly(sum(z*X**i for i,z in enumerate(Madj*rhs)),X).as_expr()

Wm=W/66
ww=Wm.subs(X,w)
def rr(p):
    a,b=S.fraction(S.cancel(p))
    if b!=1:a*=S.invert(b,ww,w)
    return S.rem(S.expand(a),ww,w)
def inv(p):return S.invert(rr(p),ww,w)
A=[a.subs(X,w)for a in AA]
a0,a1,a2,a3=A[:4]
de=rr(a0*a2-a1*a1)
assert S.gcd(de,ww)==1
su=rr((a0*a3-a1*a2)*inv(de))
pr=rr((a1*a3-a2*a2)*inv(de))
T=U.subs({u:su,v:pr})
b=S.Poly(S.rem(Wm,T,X),X)
b0,b1=[rr(b.nth(i))for i in range(2)]
den=rr(b0*a0+b1*a1)
print('W(w) special pole equation lead gcd',S.gcd(den,ww),flush=True)
assert S.gcd(den,ww)==1
rh=rr((a0*(b0*su+b1*pr)-a1*b0)*inv(den))
assert S.gcd(rr(M.det().subs({u:su,v:pr})),ww)==1
Q0=adj_num(S.Integer(1))
Q2=16*adj_num(X**2)-8*adj_num(X)+16*v*Q0
Q3=(8-16*u)*Q0
def gate(Q):
    q=S.Poly(Q,X)
    return rr((q.nth(2)+(2-rh)*q.nth(3)).subs({u:su,v:pr}))
g0,g1=map(gate,(Q2,Q3))
gh=rr(g0*g0+su*g0*g1+pr*g1*g1)
print('W(w) exact H6 norm gcd with Gaussian quartic',S.gcd(gh,ww),flush=True)
assert S.gcd(gh,ww)==1
z0=S.Poly(adj_num(U),X);z1=S.Poly(adj_num(X*U),X)
L0=prim(z0.nth(3),u,v);L1=prim(z1.nth(3),u,v)
Mdet=prim(M.det(),u,v)
T0=z0.as_expr()-z0.nth(3)*X**3;T1=z1.as_expr()-z1.nth(3)*X**3
RR0=prim(S.resultant(T0,T1,X),u,v)
print('both lead input degrees',[S.total_degree(q)for q in (L0,L1,RR0)],flush=True)
G=S.groebner([L0,L1,RR0],v,u,order='grevlex',domain='QQ')
print('both lead base',G.is_zero_dimensional,[(p.total_degree(),len(p.terms()))for p in G.polys],flush=True)
Rr=G.reduce(Mdet)[1];assert Rr==0;print('both lead remainder det',S.factor(Rr),flush=True)
