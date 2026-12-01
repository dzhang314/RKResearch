"""Actual first clean row, old-rank witnesses and exact live two-anchor collision."""
import os,runpy
from pathlib import Path
from hashlib import sha256
import sympy as S
Q=S.Rational
eq=lambda a,b=0:S.cancel(a-b)==0
a,b,s,p,t,Y=S.symbols("a b s p t Y")
Da=-a*a/2
Ua=s*s*(3*b-2*s)/(6*a*(b-a))
Ub=s*s*(2*s-3*a)/(6*b*(b-a))
x=b*s*(b-a)/(a*(2*s-3*a))
Db=a*x-b*b/2
assert eq(a*Ua+b*Ub,s*s/2) and eq(a*a*Ua+b*b*Ub,s**3/3)
assert eq(Ua*Da+Ub*Db)
assert eq(Db,a*b*(3*b-2*s)/(2*(2*s-3*a)))
assert eq(Ua*a*Da+Ub*b*Db,Ua*Da*(a-b))
assert S.factor(Ub*b*x*Da)==-a*b*s**3/12
print("actual first s cubic solve fixes x; genuine homogeneous fourth CLd read = -a*b*s^3/12 is nonzero")
I=lambda f,j:sum(c*j**(m[0]+1)/(m[0]+1)for m,c in S.Poly(f,Y).terms())
P=Y*(Y-1);Qm=Y*P
assert I(P,S.Integer(1))==-Q(1,6) and I(Qm,S.Integer(1))==-Q(1,12)
assert all(eq(I(f,S.Integer(1)),Q(2,3)*f.subs(Y,Q(1,2)))for f in (P,Qm))
print("truthful pooled p absent t/r columns force half-clock and tap 2/3; actual extra z_s condition then fails")
k,u,e,Z0,Z1=S.symbols("k u e z0 z1")
def high(D,f,g,claim):
    F=[S.Integer(0)]+[S.factor(D[j+1]-D[j])for j in range(1,5)]+[Z0,Z1]
    for h in (f,g):
        assert eq(sum(D[j]*h[j]for j in range(1,5)))
        assert eq(sum(F[j]*h[j]for j in range(1,5)))
    def L(h):
        A=S.factor(sum(h[j]*F[j+1]/(j+1)for j in range(1,5)))
        B=S.factor(sum(h[j]*F[j+2]/(j+1)for j in range(1,5))-e*A)
        return A*u+B
    I=lambda h:sum(h[j]*u**(j+1)/(j+1)for j in range(1,5))
    M=S.Poly(I(g)*L(f)-I(f)*L(g),u)
    assert M.degree()==6 and eq(M.nth(6),claim) and claim!=0
    assert eq(M.nth(5),-(e+1+t)*claim)

D=[S.Integer(0),S.Integer(1)]
for j in range(1,5):
    D.append(S.factor(-(j+1)*k*t*D[-1]/(1-(j+1)*k)))
F=[S.Integer(0)]+[S.factor(D[j+1]-D[j])for j in range(1,5)]
B=S.Matrix([[D[1],D[2]],[F[1],F[2]]])
assert eq(B.det(),-2*k*k*t*t/((2*k-1)**2*(3*k-1)))
f1,f2=(B.inv()*S.Matrix([-D[3],-F[3]])).applyfunc(S.factor)
g1,g2=(B.inv()*S.Matrix([-D[4],-F[4]])).applyfunc(S.factor)
high(D,[0,f1,f2,1,0],[0,g1,g2,0,1],
     12*k**5*t**4/(5*(2*k-1)*(3*k-1)**2*(4*k-1)**2*(5*k-1)))
for kk,D,f,g,c in [
    (Q(1,2),[0,0,1,3*t,6*t*t,10*t**3],[0,3*t*t,-3*t,1,0],[0,8*t**3,-6*t*t,0,1],t**3/5),
    (Q(1,3),[0,0,0,1,4*t,10*t*t],[0,1,0,0,0],[0,0,6*t*t,-4*t,1],Q(1,10))]:
    assert all(eq((1-(j+1)*kk)*D[j+1]+(j+1)*kk*t*D[j])for j in range(1,5))
    high(D,f,g,c)
for j in (1,2):
    pp=(p,t,S.Integer(1))
    assert eq(S.Matrix([[x**i for x in pp]for i in range(j,j+3)]).det(),
        S.prod(x**j for x in pp)*S.prod(z-y for k,y in enumerate(pp)for z in pp[k+1:]))
print("live z_t: genuine degree-six determinant repeats t, including kappa halves and thirds; exceptional Vandermonde guards")
R=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
prev=Path(os.environ.get("RK_DEPENDENT_INTERLEAVED_PACKET",str(R/"erk12-f8-four-shared-interleaved-dependent-veto")))
assert sha256((prev/"verify.py").read_bytes()).hexdigest()=="10cf37191340a1f32affe53eb2c2b641b8f1e85121048f70bf91a35dbf1172e1"
# With z_t=0, normalize t=1 and exchange names of the second live anchor and the zero anchor.
# The previous exact real quadratic arithmetic is then literal.
runpy.run_path(str(prev/"verify.py"))
