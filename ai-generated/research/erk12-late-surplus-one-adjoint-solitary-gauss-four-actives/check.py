"""Universal cubic and Simpson coefficient; finite Gaussian read using the compatible fixed-field place."""
import runpy,itertools
from pathlib import Path
from math import prod
import sympy as S
s=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-eleven-multidirty-exclusion/check.py'))['s']
p=s['p'];rate=lambda a,b:a*pow(b,-1,p)%p
def symbolic():
    x,v,y=S.symbols('x v y',nonzero=True);Q=x*(x-y)*(x-2*y);D=4*y/3-2
    T=S.expand(-3*y*D+(2*y**2-2)-y*x+2*(1-y)*(1-2*y))
    assert S.expand(T+y*(x-2*y))==0 and not S.expand(S.integrate(Q,x)-x*x*(x-2*y)**2/4)
    B=x*x*(x-2)**2/4
    P=v**3*(3*v**2-15*v+20)/48
    assert not S.expand(S.integrate(B,(x,0,v))-S.Rational(4,5)*P)
    assert S.sympify(P).subs(v,2)==S.Rational(1,3)
    assert S.Rational(1,6)*(4+2**4)-S.Rational(2**5,5)/2==S.Rational(2,15) # Simpson convention on mean, interval length 2
def census():
    W=(5,8,5);X=s['red'](s['X']);cnt=0
    F=lambda y:y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)%p
    for t in s['roots'][:4]:
        G=[int(s['red'](v)[0]) for v in s['gauss'](t)]
        E=sum(w*F(z)*prod(X-g for g in G if g!=z) for w,z in zip(W,G));assert E.degree()==2
        for e,g in itertools.permutations(G,2):
            z=rate(2*g,e);q=rate(z**3*(3*z*z-15*z+20),48)
            h=3*q*F(e)*(g-X)-F(g)*(e-X)
            assert h and E.gcd(h).degree()==0,(t,e,g);cnt+=1
    assert cnt==24
    print('24 possible other-Gaussian clean reads fail the necessary finite-pole equation, without dividing by the linear coefficient.')
if __name__=='__main__':symbolic();census()
