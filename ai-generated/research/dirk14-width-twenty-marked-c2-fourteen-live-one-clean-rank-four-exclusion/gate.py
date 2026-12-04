"""Exact single-clean rank-four contact and fixed-cardinal arithmetic."""
from math import comb
import sys
import sympy as S
from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

mode=sys.argv[1]
x,t=S.symbols("x t")
K=S.QQ.frac_field(t)
A=lambda f:S.Poly(f,x,domain=K)
L=lambda f:A(sum(co*x**i[0]/(i[0]+2) for i,co in f.terms()))
V=A(x**3-x*x+t*x-t*t/(9*(1-2*t)))
F0=L(V)
d=t/(12*t-3)
V4=V*A(x-d)
m=(L(V4)*F0.invert(V))%V
m0=-2*t*(22*t-7)/(9*(4*t-1)*(16*t-5))
m1=10*(3*t-1)/(3*(16*t-5))
assert m==A(m0+m1*x)
z=-m0/m1
assert S.cancel(z-d-t*(7*t-2)/(15*(4*t-1)*(3*t-1)))==0
C=[179,-2211,10230,-21023,16200]
quartic=sum(c*t**i for i,c in enumerate(C))
assert S.cancel(V.eval(z)-t*t*(8*t-3)*(16*t-5)*quartic/
                (3375*(2*t-1)*(3*t-1)**3*(4*t-1)**3))==0
disc=-t*t*(3*t-1)**2*(16*t-5)/(9*(2*t-1)**2)
assert S.cancel(S.discriminant(V.as_expr(),x)-disc)==0
assert S.cancel(disc.subs(t,S.Rational(7,22))+S.Rational(49,3066624))==0
print("Exact contact polynomials and the real three-clock discriminant verified.")

L7=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
D=[(i+1)*L7[i+1] for i in range(7)]
for p in (1237,1361):
    Dp=nmod_poly(D,p)
    roots=Dp.roots()
    assert Dp.degree()==6 and len(roots)==6 and all(m==1 and int(z) not in (0,1) for z,m in roots)
    counts=[]
    for which,q in ((0,[-2,7]),(1,C)):
        S0=nmod_poly(q,p)
        assert S0.degree()==len(q)-1
        total=0
        for tpoly, mult in S0.factor()[1]:
            assert mult==1
            F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(z) for z in tpoly.coeffs()]),
                             fq_type="FQ_NMOD")
            P=fq_default_poly_ctx(F); X=P.gen(); t=F.gen()
            assert t*(2*t-1)*(3*t-1)*(4*t-1)*(16*t-5)
            vv=X**3-X**2+t*X-t*t/(9*(1-2*t))
            F0=P([vv[j]/(j+2) for j in range(4)])
            normx=X*X*F0
            d=t/(12*t-3)
            if which==0:
                z=d
            else:
                z=t*(22*t-7)/(15*(4*t-1)*(3*t-1))
            assert z
            for rr,_ in roots:
                R=F(int(rr)); scale=R/z
                pq,rem=divmod(Dp,nmod_poly([-int(rr),1],p))
                assert not rem and pq.degree()==5
                H=X*scale*P([F(int(pq[j]))*scale**j for j in range(6)])
                if mode=="fast":
                    cols=[f%vv for f in (normx,X*normx,H)]
                    a,b,c=cols
                    det=(a[0]*(b[1]*c[2]-b[2]*c[1])
                         -a[1]*(b[0]*c[2]-b[2]*c[0])
                         +a[2]*(b[0]*c[1]-b[1]*c[0]))
                    assert det
                else:
                    inv=normx.inverse_mod(vv)
                    assert (H*inv%vv).degree()==2
                total+=tpoly.degree()
        counts.append(total)
    assert counts==[6,24]
    print(p,"affine-cardinal exclusions",*counts)
print("Both one-clean placements excluded at fifth pure rank four.")
