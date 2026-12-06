"""Head-only residual endpoints and fixed-Lobatto amplitude incompatibility."""
import sympy as S
from sys import argv
mode=argv[1]
assert mode in ("standard","direct")
x,A,M,s,u=S.symbols("x A M s u")
Q=S.Rational
def eq(a,b):assert S.cancel(a-b)==0
def J(p):
    if mode=="standard":
        return p.integrate()
    return S.Poly(S.integrate(p.as_expr(),(x,0,x)),x,domain=p.domain)
def res(a,b,var):
    if mode=="standard":
        return S.resultant(a,b,var)
    a,b=S.Poly(a,var),S.Poly(b,var)
    ac,bc=a.all_coeffs(),b.all_coeffs();m,n=a.degree(),b.degree()
    # Explicit Sylvester determinant over the original rational polynomial ring.
    rows=[]
    for i in range(n):rows.append([0]*i+ac+[0]*(n-1-i))
    for i in range(m):rows.append([0]*i+bc+[0]*(m-1-i))
    return S.Matrix(rows).det(method="domain-ge")
def num(p):return S.factor(S.fraction(S.cancel(p.as_expr()))[0])
# Actual dead-fifth donor mesh.
K=S.QQ.frac_field(A,M);P=lambda v:S.Poly(v,x,domain=K);X=P(x);o=P(1)
a=A/2-M/14-Q(19,7);b=(-6*A+M+18)/7
U=P(x**4+a*x**3+b*x*x+(-6*a/5-6*b/5-Q(8,7))*x+2*a/5+3*b/10+Q(3,7));V=(X-o)*U
N=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2)for j in range(1,5)for k in range(j)))
Wnum=P(x*(840*(M+8)-1680*(3*M+34)*x+8400*(M+18)*x*x-4200*(M+38)*x**3+58800*x**4))
W=Wnum.mul_ground(1/(A*M)) if mode=="standard" else X*(X-o)*(N*(X-o)).invert(U)
R=lambda p:(N*J(p).exquo(X))%U
RW,RXW,Rf,R0=map(R,(W,X*W,X*V,X*U));B=X*RW-RXW
eq(U.nth(0),-(4*A-M-8)/70)
guard=A*M*(4*A-M-8)
for q in [RW-X+o,R0]:
    G=S.groebner([num(p) for p in (Rf,B,q)]+[u*guard-1],
                   u,A,M,x,domain=S.QQ,order="lex" if mode=="standard" else "grevlex")
    assert len(G.polys)==1 and G.polys[0].as_expr()==1
print("Dead first-five mesh: both actual head-only residual branches are unit polynomial ideals.")
# Live-fifth donor mesh.
K=S.QQ.frac_field(A,M,s);P=lambda v:S.Poly(v,x,domain=K);X=P(x);o=P(1)
K4=(s-7)*(s-6)*(s-5)*(s-4)
a=(A*s-7*A-M-12*s+228)/(12*(s-7));b=(A*s-6*A-M-12*s+108)/((s-7)*(s-6))
c=6*(-6*a*s+42*a+b*s*s-13*b*s+42*b+40)/((s-7)*(s-6)*(s-5))
d=6*(-8*a*s+56*a+b*s*s-13*b*s+42*b+60)/K4
U=P(x**4+a*x**3+b*x*x+c*x+d);V=(X-o)*U
n=lambda k:S.rf(2,k)/S.rf(2-s,k)
N=P(sum(V.nth(j)*n(k)*x**(j-k-1)for j in range(1,6)for k in range(j)))
Qw=P(2*(M+12*s-48)+3*(s-4)*(M+12*s-68)*x
       +(s-5)*(s-4)*(M+12*s-108)*x*x
       +(s-6)*(s-5)*(s-4)*(M+12*s-228)*x**3/12-K4*x**4)
W=X*Qw.mul_ground(K4*(s-3)/(A*M*s*(s-1))) if mode=="standard" else X*N.invert(V)
R=lambda p:(N*J(p).exquo(X))%V
RW,RXW,Rf,R0=map(R,(W,X*W,X*V,X*U));B=X*RW-RXW
bb,ff,ww,gg=map(num,(B,Rf,RW-X+o,R0))
# All removed factors are primitive coefficient constants or earned nonzero
# guards for x not 0 or 1 and s not 0,...,7, M nonzero.
j1=S.cancel(res(bb,ww,A)/(-5*M*(s-2)*(x-1)**2))
j2=S.cancel(res(bb,ff,A)/(1050*M**2*s*x**2*(s-2)*(s-1)*(x-1)**4))
j3=S.cancel(res(bb,gg,A)/(5*M*s*x**2*(s-2)*(s-1)*(x-1)**2))
for f in (j1,j2,j3):assert S.denom(f)==1
eq(res(j1,j2,M),2540160000*x**2*(s-4)*(s-1)**2*(x-1)*(5*s*x-6*s-15*x+14))
eq(res(j3,j2,M),2688505344000000*x**2*(s-4)**2*(s-2)*(s-1)**4*(x-1)**3)
xx=(6*s-14)/(5*(s-3))
F=M*(s-3)+12*s*s-24*s+4
G=7*M*(s-2)+12*s*s-84*s+144
# Recheck substituted A-resultants directly, before cancellation.
eq(res(bb,ww,A).subs(x,xx),6*M*(s-2)*(s+1)**3*F*G/(25*(s-3)**4))
eq(res(bb,ff,A).subs(x,xx),-168*M**2*s*(s-2)*(s-1)*(s+1)**4*(3*s-7)**2*(7*F+200)*G/(625*(s-3)**7))
mm=-12*(s-3)*(s-4)/(7*(s-2))
eq(B.as_expr().subs({x:xx,M:mm},simultaneous=True),-8*(s+1)*(3*s-7)**2/(875*A*(s-3)**3*(s-2)**2))
print("Live mesh: for label not 0 or 1 both residual branches have incompatible exact resultants; no unearned moving denominator.")
# Amplitude reduction from two actual extra witnesses.
t,y,d=S.symbols("t y d");p0,p1,p2,p3,p4,p5=S.symbols("p0:6")
co={4:S.Integer(1)}
for j in range(3,-1,-1):
    co[j]=S.cancel(t*(j+1)*(j+2)*co[j+1]/((j-4)*((j+2)*t+1)))
U=S.Poly(sum(v*x**j for j,v in co.items()),x)
A_t=S.Poly(t*x*(x-1)*U.diff().as_expr()+(1-4*t)*U.as_expr(),x)
B_t=S.Poly(t*(x-1)*U.as_expr(),x)
den=(2*t+1)*(3*t+1)*(4*t+1)*(5*t+1)
det=A_t.nth(0)*B_t.nth(5)-A_t.nth(5)*B_t.nth(0)
eq(det,120*t**5/den)
eq(3*U.nth(3)**2-8*U.nth(2),240*t*t/((4*t+1)*(5*t+1)**2))
alpha=[None,-2*(t+1)/t,(t+1)*(2*t+1)/t**2,
       -(t+1)*(2*t+1)*(3*t+1)/(6*t**3),(t+1)*(2*t+1)*(3*t+1)*(4*t+1)/(120*t**4)]
beta=[None,360*t**4/den,-480*t**3*(2*t+1)/den,
      180*t*t*(2*t+1)*(3*t+1)/den,-24*t*(2*t+1)*(3*t+1)*(4*t+1)/den]
for j in range(1,5):
    eq((A_t.nth(j)*B_t.nth(5)-A_t.nth(5)*B_t.nth(j))/det,alpha[j])
    eq((A_t.nth(0)*B_t.nth(j)-A_t.nth(j)*B_t.nth(0))/det,beta[j])
F2=3*p2*y*y+4*(2*t+1)*p1*y+5*(t+1)*(2*t+1)*p0
F3=6*p3*y**3-3*(2*t+1)*(3*t+1)*p1*y-5*(t+1)*(2*t+1)*(3*t+1)*p0
F4=120*p4*y**4+8*(2*t+1)*(3*t+1)*(4*t+1)*p1*y+15*(t+1)*(2*t+1)*(3*t+1)*(4*t+1)*p0
for j,F,scale,pj in [(2,F2,3,p2),(3,F3,6,p3),(4,F4,120,p4)]:
    ratio=S.cancel(beta[j]/beta[1])
    e=pj*d**j-ratio*p1*d-(alpha[j]-ratio*alpha[1])*p0
    eq(scale*t**j*e.subs(d,y/t),F)
G=(2*t+1)**2*(t+1)
R23=S.cancel(res(F2,F3,y)/G);R24=S.cancel(res(F2,F4,y)/G)
assert S.denom(R23)==1 and S.denom(R24)==1
assert S.degree(R23,t)==3 and S.degree(R24,t)==5
D=S.Poly(429*x**6-1287*x**5+1485*x**4-825*x**3+225*x*x-27*x+1,x)
for prime in [1237,1361]:
    roots=[v for v in range(prime) if int(D.eval(v))%prime==0]
    assert len(roots)==6 and all(int(D.diff().eval(v))%prime for v in roots)
    for r in roots:
        a=D.all_coeffs();b=[a[0]]
        for j in range(1,6):b.append((a[j]+r*b[-1])%prime)
        vals=dict(zip((p0,p1,p2,p3,p4,p5),b[::-1]))
        RR=[S.Poly(v.subs(vals,simultaneous=True),t,modulus=prime) for v in (R23,R24)]
        assert [v.degree() for v in RR]==[3,5]
        assert S.gcd(*RR).degree()==0
    print(f"Fixed Lobatto roots mod {prime}: reduced resultant degrees 3,5 and coprime at all six roles.")
