#!/usr/bin/env python3
"""Exact normalized shape and same-field four-atom tests."""
from hashlib import sha256
from math import prod
from pathlib import Path
import sys
from sympy import Matrix,Poly,QQ,Rational as Q,cancel,expand,symbols
from moments import F,q,j,p,B,Y,theta,t,shape

R=Path(__file__).resolve().parents[1]
P=R/"dirk14-wide-w9-exact-return"
s=P/"SHA256SUMS"
assert sha256(s.read_bytes()).hexdigest()=="bda39bcd5c31a3b6ddaccc7a06bd6b1cab5b269d7a894dac08a315dc7d5a44d1"
for ln in s.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from fieldshape import early,gates,ingress

def exact():
    A,b,c,U=symbols("A b c U")
    Q3=U**3+A*U*U+b*U+c
    K=QQ.frac_field(A,b,c)
    q0=Poly(Q3,U,domain=K)
    j0=Poly(U*Q3,U,domain=K).integrate()
    vals=[Poly(cancel(f/U),U,domain=K).rem(q0)
          for f in (j0.as_expr(),U*j0.as_expr(),j0.integrate().as_expr())]
    rows=[[f.nth(i)for f in vals]for i in range(3)]
    assert cancel(Matrix(rows).det()+c*c*(9*A*A*c-A*b*b-18*b*c)/21600)==0
    L=(54*B*Y-B-15*Y)/(9*(16*B-5))
    D=Y*(12*B*Y-B-3*Y)/(18*(16*B-5))
    assert cancel(L*j.as_expr()-p*D-j.integrate().as_expr())==0
    u=Poly(cancel(j.as_expr()/Y),Y,domain=F).rem(q)
    v=(Poly(Y,Y,domain=F)*u).rem(q)
    assert cancel(u.nth(0)*v.nth(1)-u.nth(1)*v.nth(0)-B**4*(16*B-5)/(32400*(2*B-1)**2))==0
    assert cancel(D.subs(Y,theta))==0
    assert cancel(t-L.subs(Y,t)-theta)==0
    assert cancel(q.discriminant()+B**2*(3*B-1)**2*(16*B-5)/(9*(2*B-1)**2))==0
    want={
      6:-B**10*(3*B-1)*(10*B-3)**2*(16*B-5)**3/(4251528000*(2*B-1)**6*(4*B-1)**3),
      7:-B**12*(8*B-3)*(10*B-3)**2*(16*B-5)**4*(16200*B**4-21023*B**3+10230*B**2-2211*B+179)/
           (14348907000000*(2*B-1)**7*(3*B-1)**2*(4*B-1)**6),
    }
    for n in (6,7):
        D0=Poly((Y-theta)*(Y-t if n==7 else 1),Y,domain=F)*j
        assert cancel(D0.resultant(q)-want[n])==0
        v=D0.invert(q)
        assert (v*D0).rem(q).as_expr()==1
    assert cancel(p.subs(Y,theta)-B**3*(3*B-1)*(10*B-3)*(16*B-5)/
           (81*(2*B-1)*(4*B-1)**4))==0
    assert cancel(j.eval(theta)-B**4*(10*B-3)*(16*B-5)*(24*B-7)/
           (4860*(2*B-1)*(4*B-1)**5))==0
    print("Exact normalized quartic polynomial identity, actual return and regular clock, and both unit/height pole factorizations.")

def bind():
    K,s,t0,_,_=ingress()
    F4,F7,w,p0,V0,W0,M,ys,hs,pack=early(K,s,t0)
    assert not F4 and not F7
    P,X,o,i,Q0,J,E,H,fit=pack
    assert p0.degree()==4 and V0.degree()==2
    sigma=-p0[(3,)]/p0[(4,)]
    b=p0[(2,)]/(p0[(4,)]*sigma**2)
    a=V0[(2,)]*sigma
    B0=-a
    assert b and a and sigma
    assert p0[(1,)]/(p0[(4,)]*sigma**3)==-b*b/(9*(1-2*b))
    def ev(r):
        f,g=cancel(r).as_numer_denom()
        def pol(z):
            u=o
            for c in Poly(z,B,domain=QQ).all_coeffs():u=u*b+K.from_sympy(c)
            return u
        z=pol(g);assert z
        return pol(f)/z
    P0=P.from_dict({(j,):p0[(j,)]*sigma**(j-4)/p0[(4,)]for j in range(1,5)})
    V=P.from_dict({(j,):V0.get((j,),o)*sigma**(j-1)for j in range(3)})
    th=ev(theta);tt=ev(t)
    assert th and E(P0,th) and E(J(P0),th) and tt and tt!=th
    assert E(V,th) and E(P0,tt)
    shapes=[*[z/sigma for z in ys],w/sigma]
    M6=H([o,*shapes])
    assert J(P0)-P0*V==B0*M6
    for n in (6,7):
        y=[th,*shapes]+([tt] if n==7 else [])
        assert len(set(y))==n and all(y)
        hh=[E(J(P0),th)/E(V,th),*[E(P0,z)for z in y[1:]]]
        assert all(hh)
        for j in range(n+1):
            m=sum((v**(j+1)/(hh[k]*prod((v-w for i,w in enumerate(y)if i!=k),start=i))
                   for k,v in enumerate(y)),o)
            assert m==a*ev(shape(n)[j])
    print("All original cardinal sums match the normalized four-atom coefficients in the true real degree-nine eighth field.")
    print("The appended regular target was only a test of the scalar functions, not an actual ninth.")
if __name__=="__main__":
    exact()
    bind()
