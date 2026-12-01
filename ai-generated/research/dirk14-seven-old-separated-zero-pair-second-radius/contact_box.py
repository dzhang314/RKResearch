"""Certify a nonpolar real root of the two true chronology contacts."""
from functools import reduce
from math import comb
from operator import mul
import sympy as S
from flint import arb,fmpq,ctx
from general_cofactor import calculation

p=S.Rational
q=fmpq
ctx.prec=192
Z,O=arb(0),arb(1)
A,C=p(81,256),p(1,9)
L,R=p(9,40),p(73,320)
b,Y=S.symbols("b Y")
I=lambda f:sum(a/(2*j+1)for (j,),a in S.Poly(S.cancel(f),Y).terms())
prod=lambda aa:reduce(mul,aa,S.S(1))
F=Y*(Y-1)*(Y-A)*(Y-b)*(Y-C)
def polynomials():
    d=S.factor(I(Y*F)/I(F))
    fs=(Y-b)*(Y-C)*(Y-d)
    j=-(Y-1)**2*(2*Y+1-3*A)/12
    e=S.factor(-I(fs*j))
    u=S.factor(I(fs)*I(Y*(1-Y)*(Y-A))/e)
    ss=[0,1,A,b,C,d]
    wc=[S.factor(I(prod(Y-t for k,t in enumerate(ss)if k!=i))/
                 prod(x-t for k,t in enumerate(ss)if k!=i))for i,x in enumerate(ss)]
    def sp(g):
        P=S.Poly(g,b)
        n=P.degree()
        cc=S.Poly(P.as_expr().subs(b,L+(R-L)*b).expand(),b)
        aa=[sum(cc.nth(j)*p(comb(i,j),comb(n,j))for j in range(i+1))for i in range(n+1)]
        return 1 if all(x>0 for x in aa)else -1 if all(x<0 for x in aa)else 0
    def sign(g):
        a,z=S.cancel(g).as_numer_denom()
        s,t=sp(a),sp(z)
        assert s and t
        return s*t
    assert sign(d)==1 and sign(1-d)==1 and sign(u)==1 and sign(1-u*u)==1
    assert not S.cancel(I(F*(Y-d))) and not S.cancel(I(fs)*I(Y*(1-Y)*(Y-A))+u*I(fs*j))
    assert all(sign(m)for m in (I(F),e,*wc))
    for i,x in enumerate(ss):
        for t in ss[i+1:]:assert sign(x-t)
    for h in [p(1,25),p(9,25),p(3,5)]:
        assert all(sign(x-h)for x in ss)
    assert all(sign(u*u-h)for h in ss+[p(1,25),p(9,25),p(3,5),p(1,4)])
    print("Uniform exact scalar/cardinal separation, live-signs and primitive pivot in second-radius bracket.",
          [sign(x)for x in wc],flush=True)
    return d,u

def evaluators(out):
    def expr(g):
        p,d=S.cancel(g).as_numer_denom()
        def coeff(h):
            return [arb(q(str(a)))for a in S.Poly(h,b).all_coeffs()]
        def ev(c,t):
            s=c[0]
            for a in c[1:]:s=t*s+a
            return s
        nc,dc=coeff(p),coeff(d)
        return lambda t:ev(nc,t)/ev(dc,t)
    return list(map(expr,out))


def atlas(P):
    evd,evu=evaluators(P)
    B=q(str(L));C0=q(str(R))
    a,c=arb(q(str(A))),arb(q(str(C)))
    nz=lambda x:x>0 or x<0
    ss=lambda x:1 if x>0 else -1 if x<0 else 0
    def checks(b,which):
        d,u=evd(b),evu(b)
        f=calculation(a,b,c,d,u,Z,O,lambda x:x.sqrt(),nz)
        A0,A2=f['aff'],f['axis']
        k=f['k']
        amp=A2[which]
        mu=-A0[which]/k.check(amp)
        v=f['alpha']+f['beta']*u+mu*(u*u-d)
        return [f['numerator'],f['rank2'],amp,v]
    l=checks(arb(B),0);r=checks(arb(C0),0)
    sl,sr=ss(l[0]),ss(r[0])
    assert sl*sr==-1
    for j in range(9):
        m=(B+C0)/2
        g=checks(arb(m),0)
        z=ss(g[0])
        assert z
        if z==sl:B=m
        else:C0=m
    print("Narrow exact rational crossing bracket",B,C0,flush=True)
    l=checks(arb(B),0);r=checks(arb(C0),0)
    assert ss(l[0])==sl and ss(r[0])==sr
    aim=list(map(ss,(l[1],l[2],l[3])))
    assert all(aim) and aim==list(map(ss,(r[1],r[2],r[3])))
    print("Actual cofactor numerator endpoint signs",sl,sr,
          "; rank minor, live affine pivot, co-site cofactor signs",aim,flush=True)
    Q=[(B,C0,0)]
    ok=0;m=0
    while Q:
        x,y,i=Q.pop()
        try:
            zz=checks(arb((x+y)/2)+arb(0,(y-x)/2),0)
            if all(s*v>0 for s,v in zip(aim,zz[1:])):
                ok+=1;m=max(m,i);continue
        except ZeroDivisionError:pass
        assert i<16,(x,y)
        h=(x+y)/2
        Q.extend(((h,y,i+1),(x,h,i+1)))
    print("Certified all contact pivots and nonzero pooled marker across bracket",ok,m,flush=True)
    print("A genuine real contact zero exists, with a unique quadratic solving both actual chronology read equations at that zero.",flush=True)
    return B,C0,checks

if __name__=="__main__":
    atlas(polynomials())
