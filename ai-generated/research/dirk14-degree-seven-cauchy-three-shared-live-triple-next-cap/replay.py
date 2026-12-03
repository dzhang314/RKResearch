import sympy as S
x,t,y=S.symbols("x t y")
q=S.Rational
J=lambda p,u:S.Poly(p,x).integrate().eval(u)
P=[0,1,t,y]
L=[S.prod((x-b)/(a-b)for b in P if b!=a)for a in P]
C=[S.Poly(p,x).nth(3)for p in L]
h1=q(1,6);g1=q(1,12)
Aqp=t**3/(6*(t-1))
Aqq=t*(2*t-3)/(6*(t-1))
gq=Aqp*h1
de=3*(t-1)*(t-2)
gsl=q(1,2)+(t-q(1,2))/de
eps=gsl-q(1,2)
self0=gsl+h1/(t-1)
L4_p=S.factor((t*t+t+1-q(9,5))/eps)
L4_q=S.factor((Aqp+Aqq*t**4-t**5/5)/gq)
Lg_p=S.factor((-g1/(t-1)+gq/(t*(t-1))+self0*gsl-q(1,4))/eps)
Lg_q=S.factor(q(1,2)+Aqq)
af=lambda a,b:S.factor(a+(b-a)*(y-1)/(t-1))
L4=af(L4_p,L4_q)
Lg=af(Lg_p,Lg_q)
K=x*(x-1)*(x-t)*(x-y)
br=S.factor(L4-(1+t+y)*de)
g=S.factor(-J(K,y)/br)
m=[S.factor(J(p,y)+de*g*c)for p,c in zip(L,C)]
E=S.factor((g1-gsl*h1)*m[1]+gsl*g+m[2]*gq+m[3]*g-g*Lg)

N=(t*t-4*t+1)*y+t*t+t
L=(4*t*t-13*t+4)*y+t*t+t
assert S.cancel(br+3*(t-1)*L/(5*(2*t-1)))==0
assert S.cancel(E-y**3*(y-t)*(y-1)*N**2/(12*(t-2)*(t-1)*L**2))==0
print("The exact next marked residual is a square, independent of the unequal second height and any scalar-adjusting print amplitude.")

from itertools import permutations
from flint import nmod_poly as P
from math import prod
p=1237
R=[184,435,507,731,803,1054]
assert S.isprime(p) and len(set(R))==6 and not set(R)&{0,1}
Jac=S.Poly(S.jacobi(6,1,1,2*x-1),x).monic()
assert all(int(c.q)%p!=0 for c in Jac.all_coeffs())
Zp=P([0,1],p)
assert P([int(c.p)*pow(int(c.q),-1,p)%p
          for c in reversed(Jac.all_coeffs())],p)==prod(Zp-r for r in R)
n=0
for a,b,c in permutations(R,3):
    t0=b*pow(a,-1,p)%p
    y0=c*pow(a,-1,p)%p
    assert (t0-2)%p!=0 and (2*t0-1)%p!=0
    assert ((t0*t0-4*t0+1)*y0+t0*t0+t0)%p!=0
    assert ((4*t0*t0-13*t0+4)*y0+t0*t0+t0)%p!=0
    Q=Zp*(Zp-a)*(Zp-b)*(Zp-c)
    U=sum(int(k)*pow(c,i+1,p)*pow(i+1,-1,p)for i,k in enumerate(Q.coeffs()))%p
    assert U!=0
    n+=1
assert n==120
print("All 120 ordered Lobatto triples have live ratio guards, actual quartic hulls and nonzero square numerator.")

from hashlib import sha256
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-three-shared-live-triple-prefix"/"replay.py"
assert sha256(base.read_bytes()).hexdigest()=="aa597066ce3e113f437c072b8fd0885925b8ccdc188b7ca3f635f270e80af082"
with redirect_stdout(StringIO()):
    F=run_path(str(base))
Z,nz,bb,dot,hull,integ,solve,matrix=[F[k]for k in ("Z","nz","bb","dot","hull","integ","solve","matrix")]
caps=(
    (4,".0001499",".0001500",".20893",".20894","-.00003927","-.00003926"),
    (5,".0023030",".0023031",".15718",".15719",".00020836",".00020837"),
)
for i,B in enumerate(F["BRANCHES"],1):
    X,wn=B["X"],B["wn"]
    p,y=X[1:3]
    C4=solve(B["W9"][1:4],B["DR"](4)[1:4])
    MG=[wn[k]*v for k,v in enumerate(B["act"](B["gv"]))]
    CG=solve(B["W9"][1:4],MG[1:4])
    for j,a,b,E,F0,L,H in caps:
        x=X[j]
        K=hull([Z,p,y,x])
        U=C4[1]+C4[2]*x-B["delta"]*(p+y+x)
        before=integ(K,x)+B["gv"][j]*U
        assert bb(a)<before<bb(b)
        g=-integ(K,x)/nz(U)
        ratio=g/(2*nz(B["gv"][j]))
        assert bb(E)<ratio<bb(F0)
        m=solve(matrix([Z,p,y,x]),[x,x*x/2,x**3/3,x**4/4+B["delta"]*g])
        tap2=(g-m[1]*B["h1"])/nz(B["h2"]-B["h1"])
        row=[m[0],m[1]-tap2,m[2],tap2,m[3]]
        res=dot(row,B["gv"][:4]+[g])-g*(CG[1]+CG[2]*x)
        assert bb(L)<res<bb(H)
    print(f"Seed {i}: original D4 fixes each candidate amplitude, and both actual MG reads fail strictly.")
