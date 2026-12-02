"""Literal S-dual before both later twin copies: two genuine fifth primitives."""
from pathlib import Path
import hashlib
import os
import runpy
from sympy import QQ, symbols, factor, Poly
from sympy.polys.fields import field

p = Path(os.environ.get("RK_TWIN_BEFORE_RANK_ONE",
    Path(__file__).resolve().parent.parent / "erk12-f8-two-twins-before-both-rank-one-fifth-veto"))
checks = {
    "verify.py": "3cb58ae6356659dbf7fef841bd21d402625787b6df617d8361c1329e9c5a319f",
}
for file, expected in checks.items():
    assert hashlib.sha256((p / file).read_bytes()).hexdigest() == expected
setup = runpy.run_path(str(p / "verify.py"))["setup"]


def rankone():
    K,s,u,b=field('s,u,b',QQ)
    S,U,B=symbols('s u b')
    D=setup(K,s,u,b)
    d_a,d_s,d_p=D['d'][1],D['d'][3],D['d'][2]
    base,vg,vh=D['set_p'](K.zero)
    for X,expected in ((vg,(1-s)*b*(1-s/2)), (vh,(1-s)*b*d_p)):
        assert X[3]-(d_s/d_a)*X[1]==expected
    eta=D['hu']/D['gu']
    raw=d_a*(vh[3]-eta*vg[3])-d_s*(vh[1]-eta*vg[1])
    A=4*s*u-6*s-3*u*u+4*u
    assert raw==d_a*(1-s)*b*d_p*(-3*(u-s)**2)/A
    assert factor(A.as_expr().subs(S,2)+3*(U-2)**2)==0
    print('rank one: the literal fourth-contrast minor is live, including scalar-g-zero')

def virtual():
    K,s,b,k=field('s,b,k',QQ)
    S,B,E,Y=symbols('s b k Y')
    from sympy import integrate
    rigid=integrate(Y*(Y-S)*(Y-1)**2,(Y,0,S))
    assert factor(rigid+S**3*(3*S**2-10*S+10)/60)==0
    assert Poly(3*S**2-10*S+10,S).discriminant()==-20
    assert Poly(3*S**2-10*S+10,S).LC()>0
    u=s*(5-3*s)/(5*(2-s))
    D=setup(K,s,u,b)
    from sympy import Symbol
    U=Symbol('u')
    assert factor(integrate(Y*(Y-1)*(Y-S)*(Y-U),(Y,0,S))+
                        S**3*(3*S**2-5*S*U-5*S+10*U)/60)==0
    assert not D['I'](s)
    assert factor(u.as_expr().subs(S,QQ(5,2))-QQ(5,2))==0
    assert not u.as_expr().subs(S,QQ(5,3))
    print('virtual same-clock dual: s2 is live, and its pure quartic contact fixes u')
    G,g,h=D['set_p'](k)
    F=D['set_s'](K.zero,K.zero)
    # The independent input Yd, not Y times a pooled scalar surrogate.
    assert not F[2]
    debt=[D['dot'](F,v).as_expr() for v in (g,h)]
    assert all(not z.has(B) for z in debt)
    A=[Poly(x.as_numer_denom()[0],E)for x in debt]
    assert [a.degree()for a in A]==[1,1]
    det=A[0].nth(1)*A[1].nth(0)-A[1].nth(1)*A[0].nth(0)
    assert factor(det-25*S**12*(S-2)**2*(S-1)**2*(2*S-5)*(2*S-3)*(3*S-5))==0
    print('true virtual Lg,Lh: independent affine equations in raw u-tap, with collision-only determinant')

if __name__=='__main__':
    rankone()
    virtual()
