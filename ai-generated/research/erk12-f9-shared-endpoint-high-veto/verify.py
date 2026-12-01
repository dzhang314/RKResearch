"""Exact original old moment, determinant and pure scalar/forward checks."""
from pathlib import Path
from hashlib import sha256
from runpy import run_path
import os
import sympy as S
RDIR=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
pins={'erk12-twenty-f9-r4-radau-eleven/profiles.py':'d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb',
      'erk12-twenty-f8-r6-prefixed-span-forced/README.md':'89fdfdd8128d9fb56030293e68437208e856ab394a22481aa020be0b12e1a25f',
      'erk12-twenty-f8-rank-two-scaled-square/README.md':'06717ba8bb5c42abfb28b0a8a6fea6ad6cacb28b64c1c77cc82dad7d0e5b920e'}
for f,d in pins.items():
    assert sha256((RDIR/f).read_bytes()).hexdigest()==d, f
Q=S.Rational
Y,a,b,u,w,p,t=S.symbols('Y a b u w p t')
I=lambda f,x:S.integrate(f,(Y,0,x))
eq=lambda f,g=0:S.cancel(f-g)==0

# Original rank-three plane primitive distinction, unconditional on signs.
G=Y*(Y-p)*(Y-p/2)
assert eq(I(G,t),t**2*(t-p)**2/4)
assert eq(I(G,p),0)
assert eq(I(Y**2*(Y-p)**2,p),p**5/30)
print('full old fourth plane: actual first and second primitive functionals are independent')

# Derive the two basis coordinates FROM the actual paid RK4 output moments.
Sq=Y**2*(Y-1)**2
Tu=Y*(Y-1)*(Y-Q(1,2))*(Y-u)
assert eq(S.diff(Sq*(Y-u),Y),Sq+4*Tu)
assert eq(I(Sq,1),Q(1,30)) and eq(I(Tu,1),-Q(1,120))
m0=I(Y*(Y-a)*(Y-b)*(Y-1),1)
ga=I(Y*(Y-b)*(Y-1),1)/(a*(a-b)*(a-1))
da=-a*a/2
m1=-(a-b)*(a-1)*ga*da
C0=S.factor((m0-I(Tu,1))/(I(Sq,1)-I(Tu,1)))
C1=S.factor(m1/(I(Sq,1)-I(Tu,1)))
assert eq(C0,-(2*a-1)*(2*b-1))
assert eq(C1,a*(2*b-1))
sigma0=C0*Sq+(1-C0)*Tu
sigma1=C1*(Sq-Tu)
N0=S.cancel(sigma0.subs(Y,a)/(da*(a-1)))
N1= S.cancel((sigma1.subs(Y,a)+da*(a*a-1))/(da*(a-1)))
B0=sigma0.subs(Y,w);B1=sigma1.subs(Y,w)
assert eq(B1*N0-B0*(N1-w-1),-w*(w-a)*(w-b)*(u-w)*(w-1))
print('from actual c^4 and C^2 d, original B compatibility is -w(w-a)(w-b)(u-w)(w-1); d_B not divided')

# Independently check the signed midpoint guard and the needed source identities.
F=run_path(str(RDIR/'erk12-twenty-f9-r4-radau-eleven/profiles.py'))
F['verify']()
poly=lambda vs:sum((q*Y**j for j,q in enumerate(vs)),S.Integer(0))
K=Y*(Y-1)*(2*Y-1)
hplus0=I(K,Y)
basis=[K,K*(2*Y-1)**2]
assert eq(hplus0,Y**2*(Y-1)**2/2)
assert hplus0.subs(Y,Q(1,2))==Q(1,32)
for n in (6,7):
    for tree in F['levels'][n]:
        if n==6:
            h=poly(F['rho'](tree))
            h1=poly(F['rho']((tree,)))
            U=S.cancel((h1-I(h,Y))/K)
            assert S.Poly(U,Y).degree()<=3
        if n==7 and len(tree)!=1:
            rho=poly(F['rho'](tree))
            assert (S.Poly(S.cancel(rho/K),Y).degree()<=3 and rho.subs(Y,0)==rho.subs(Y,1)==0)
G4=S.Poly(S.jacobi(4,1,1,2*Y-1),Y).monic().as_expr()
G5=S.Poly(S.jacobi(5,1,1,2*Y-1),Y).monic().as_expr()
assert S.Poly(G5,Y).count_roots(0,1)==5
assert G4.subs(Y,Q(1,2))!=0 and G5.subs(Y,Q(1,2))==0
for P,n in ((G4,4),(G5,5),((Y-Q(1,2))*G5,4)):
    assert all(eq(I(Y*(1-Y)*P*Y**j,1))for j in range(n))
# Gram degree bound includes the largest h primitive, at degree six.
for h in basis:
    f=I(h,Y)
    assert f.subs(Y,1)==0
    g=S.cancel(f/(Y*(Y-1)))
    assert S.Poly(g,Y).degree()<=4
    assert all(S.Poly(Y*(Y-1)*(1-Y)*((2*Y-1)*Y**j-g)*Y**k,Y).degree()<=11
               for j in range(4) for k in range(5))
print('actual forward ranks and unary parent paid remainder; sign-free eight-site midpoint guard; true midpoint Gram contradiction at I_m h0=1/32')
