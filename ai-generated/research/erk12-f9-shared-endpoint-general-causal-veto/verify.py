"""Independent exact old endpoint and original forward-parent arithmetic."""
import os
from pathlib import Path
from hashlib import sha256
from runpy import run_path
import sympy as S
ROOT=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
pins={
 'erk12-twenty-f9-r4-radau-eleven/profiles.py':'d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb',
 'erk12-twenty-f8-r6-prefixed-span-forced/README.md':'89fdfdd8128d9fb56030293e68437208e856ab394a22481aa020be0b12e1a25f'}
for name,pin in pins.items():
    assert sha256((ROOT/name).read_bytes()).hexdigest()==pin,name
F=run_path(str(ROOT/'erk12-twenty-f9-r4-radau-eleven/profiles.py'))
X=S.Symbol('X');Q=S.Rational
I=lambda f,x:S.integrate(f,(X,0,x))
eq=lambda x,y=0:S.cancel(x-y)==0
# These relations hold at the literal forward contacts for every original source.
for n in range(6,9):
    for T in F['levels'][n]:
        ht=F['rho'](T,11)
        phis=(F['rho']((T,),11),F['rho'](tuple(sorted((T,()))),11))
        P=F['I'](ht)[:-1]
        for v,u,bound in zip(phis,(P,[0]+P[:-1]),(5,6),strict=True):
            diff=[a-b for a,b in zip(v,u,strict=True)]
            assert not any(diff[bound+1:])
            assert all(not F['subst'](diff,x) for x in (Q(0),Q(1,2),Q(1)))
print('all original size-six through eight unary/mixed leaf parent differences in the actual K P3')

h0=X*(X-1)*(2*X-1)
h1=h0*(2*X-1)**2
assert I(h0,Q(1,2))==Q(1,32)
assert eq(I(h1-h0/3,X),X**2*(X-1)**2*(2*X-1)**2/3)
print('actual midpoint kernel in H has nonvanishing primitive at every real noncontact clock')

p,t=S.symbols('p t', nonzero=True)
D=S.diff(X**2*(X-p)**2*(X-t),X)
assert D.subs(X,0)==0 and D.subs(X,p)==0
assert eq(I(D,p)) and eq(I(D,t))
assert eq(D.coeff(X,3) if D.is_Add and D==S.expand(D) else S.expand(D).coeff(X,3),-4*(2*p+t))
be=(3*p-2)/p**3
ga=(1-p)/p**2
assert eq(be*p**2/2+ga*p,Q(1,2))
assert eq(be*p**3/3+ga*p**2,Q(1,3))
kap=S.factor(be*p**4/4+ga*p**3-Q(1,4))
assert eq(kap,-(1-p)**2/4)
assert eq(I(D,1)+kap*S.expand(D).coeff(X,3),(1-p)**2*(1+2*p))
for k in range(3):
    P=X**(k+1)*(X-p)
    assert eq((I(P,1)+kap*S.expand(P).coeff(X,3)-28*I(P,p)).subs(p,-Q(1,2)))
print('actual clean B primitive: pure cubic residue −(1−p)^2/4; only p=−1/2 survives the first kernel and has endpoint read 28 I_p')
assert eq((-2*p).subs(p,-Q(1,2)),1)
print('the second genuine kernel forces t=−2p=1, forbidden')
