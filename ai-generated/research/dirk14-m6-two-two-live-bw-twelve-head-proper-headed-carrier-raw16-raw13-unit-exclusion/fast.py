"""Exact multivariate polynomials and algebraic number-field Euclidean gcds."""
import sympy as s
from constants import FACTORS,FIBRES,result

x,u,w,X=s.symbols('x u w X')
ca=s.cancel
def pf(cs,z):
    return sum(c*z**i for i,c in enumerate(cs))
def I(p):
    return s.Poly(p,X).integrate().as_expr()
def ev(p,a):
    return ca(p.subs(X,a))
def polynomial(expr,*gens):
    p=s.Poly(ca(expr),*gens,domain=s.QQ)
    return p.as_expr()
def deg(p,z):
    return -1 if p == 0 else s.degree(p,z)

def main():
    q=x*x-4*x+1; d=5*x*x-14*x+5; dm=(x-2)*(2*x-1)
    y=-x*(x+1)/q; ly=q*u+x*(x+1)
    phi=lambda v:(6*(1-x)**2*v-x*(x+1))/(5*dm)
    mu=q/(10*dm)
    p3=X*(X-1)*(X-x); p4=(X-y)*p3
    L3,J4,J4x=map(I,(p3,p4,X*p4))
    E=ev(L3,1); Y=ev(L3,y)
    P=ev(p4,u); N=w*P-ev(L3,u); alpha=phi(u)-y
    psi=ca(u*(phi(0)-y)*(u-1)*(u-y)/y
           +ev(J4x,1)/E*u*(u-y)/(1-y)
           +ev(J4x,y)/Y*u*(u-1)/(y*(y-1)))
    h=I(-X*L3+(X/4+u*(w-s.Rational(1,4)))*p4)
    denQ=10*dm*q
    denV=60*dm*q**2*d
    denH=240*(x-2)*q**3*d
    fQ=polynomial(denQ*(alpha*w*w+(alpha+mu*u-(u-y))*w+mu*u),x,u,w)
    fV=polynomial(denV*(ev(J4x,u)+N*psi-u*P*(alpha*w+mu*u))
                  /(u**2*(u-1)*ly),x,u,w)
    fH=polynomial(denH*((y-1)*ev(h,u)+u*(u-1)*N*ev(h,y)/(y*Y)
                      -u*(u-y)*N*ev(h,1)/E)/(u**2*(u-1)*(x-1)*ly),x,u,w)
    assert [deg(f,w) for f in (fQ,fV,fH)] == [2,1,2]
    A=polynomial(s.resultant(fQ,fV,w)/(u*dm*q**2),x,u)
    B=polynomial(s.resultant(fH,fV,w)/(u*dm*q**2*(x-u)*d),x,u)
    assert [s.Poly(p,x,u).degree_list() for p in (A,B)] == [(12,5)]*2
    exact=s.Poly(s.resultant(A,B,u),x,domain=s.QQ)
    prescribed=s.Poly(s.prod(pf(c,x)**k for c,k in FACTORS),x,domain=s.QQ)
    assert exact.degree()==prescribed.degree()==118
    assert exact.monic()==prescribed.monic()
    assert ca(phi(0)-y)==ca(3*x*(x+1)*(3*x*x-7*x+3)/(5*dm*q))
    rows=[]; last=None
    for cs,_ in FIBRES:
        f=s.Poly(pf(cs,x),x,domain=s.QQ)
        assert f.is_irreducible
        K=s.QQ.alg_field_from_poly(f,alias='a')
        a=K.unit
        def rk(F):
            ret=K.zero
            for c in s.Poly(F,x,domain=s.QQ).all_coeffs():
                ret=ret*a+K.convert(c)
            return ret
        def ku(F):
            return s.Poly.from_dict({(j,):rk(c) for (j,),c in s.Poly(F,u).terms()},u,domain=K)
        g=s.gcd(ku(A),ku(B)).monic()
        h=g.sqf_part().monic()
        left=h.exquo(s.gcd(h,ku(u*(u-1)*(u-x)*ly))).monic()
        rows.append((g.degree(),h.degree(),left.degree()))
        if left.degree()==0:
            continue
        assert left.degree()==1 and f.degree()==11
        def kw(F):
            co={}
            for (j,),c in s.Poly(F,w).terms():
                r=ku(c).rem(left)
                assert r.is_zero or r.degree()==0
                co[(j,)]=r.rep.nth(0)
            return s.Poly.from_dict(co,w,domain=K)
        fq,fv,fh=map(kw,(fQ,fV,fH))
        last=(deg(fq.as_expr(),w),deg(fv.as_expr(),w),deg(fh.as_expr(),w),s.gcd(fq,fh).degree())
    result(rows,last)

if __name__ == '__main__':
    main()
