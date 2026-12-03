"""An exact three-truthful-horizon geometry for the degree-eight F15 decoder."""
from fractions import Fraction as Q
from flint import arb, fmpq,ctx
import sympy as S

ctx.prec=1400
x,z,t,B=S.symbols("x z t B")
E=S.Rational(1,2)
F=S.Poly(2016*z**4-6510*z**3+7143*z**2-3108*z+475,z)
Z0=arb(0)
ONE=arb(1)

def ar(v):
    r=Q(v)
    return arb(fmpq(r.numerator,r.denominator))
def cast(v):
    return ar(str(v))
def bn(a,b):
    a,b=Q(a),Q(b)
    p,q=(a+b)/2,(b-a)/2
    return arb(fmpq(p.numerator,p.denominator),fmpq(q.numerator,q.denominator))
def nz(v):
    assert 0 not in v,v
    return v
def zr(v):
    v=arb(v)
    assert 0 in v and v.rad()<ar("1e-94"),v
def val(a,t):
    q=Z0
    for u in reversed(a):
        q=q*t+u
    return q
def I(a,t=ONE):return sum((u*t**(j+1)/(j+1) for j,u in enumerate(a)),Z0)
def mul(p,q):
    o=[Z0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):o[i+j]+=a*b
    return o
def nodal(rr):
    p=[ONE]
    for r in rr:p=mul(p,[-r,ONE])
    return p
def terms(f,x):
    p=S.Poly(f,x)
    return [p.nth(i)for i in range(p.degree()+1)]
def prim(p,t):
    return sum(a*t**(i+1)/(i+1) for i,a in enumerate(terms(p,x)))
def abspos(v):
    return 1 if v>0 else -1 if v<0 else 0
def bisection(p, aa,bb,count=490):
    a,b=Q(aa),Q(bb)
    l,r=(abspos(val(p,ar(q))) for q in (a,b))
    assert l*r==-1,(a,b,l,r)
    for i in range(count):
        m=(a+b)/2
        s=abspos(val(p,ar(m)))
        assert s,(i,a,b,m)
        if s==l:a=m
        else:b=m
    return bn(a,b)

def exact():
    c,d,f=S.symbols("c d f")
    R=x**4+B*x**3+c*x*x+d*x+f
    Z=x*(x-1)*R
    A=[prim(X,E)for X in (Z,x*Z,x*x*Z)]
    M,rhs=S.linear_eq_to_matrix(A,[c,d,f])
    assert S.factor(M.det()) != 0
    Rc=S.expand(R.subs(S.solve(A,(c,d,f))))
    assert all(prim(x**i*x*(x-1)*Rc,E)==0 for i in range(3))
    zz=[S.factor(prim(x*(x-1)*(x-E)*Rc*x**i,z))for i in range(2)]
    p,q=[S.Poly(S.cancel(v/(z**2*(2*z-1)**2)),B)for v in zz]
    num=S.factor(q.nth(1)*p.nth(0)-p.nth(1)*q.nth(0))
    k=S.cancel(num/(F.as_expr()*z**2*(2*z-1)**2))
    assert k.is_Rational and k!=0
    P=S.Poly(p.nth(1),z)
    assert S.gcd(P,F).degree()==0
    Bz=S.rem(-S.invert(P,F).as_expr()*p.nth(0),F.as_expr(),z)
    assert all(S.rem(S.expand(v.subs(B,Bz)),F.as_expr(),z)==0 for v in zz)
    Rz=sum(x**i*S.rem(v.subs(B,Bz), F.as_expr(),z)for i,v in enumerate(terms(Rc,x)))
    G=prim(x*(x-1)*(x-E)*(x-z)*Rz,t)
    W,rem=S.div(G,t*t*(t-E)**2*(t-z)**2,t)
    if rem:
        assert all(S.rem(v,F.as_expr(),z)==0 for v in terms(rem,t))
    W=sum(t**i*S.rem(v,F.as_expr(),z)for i,v in enumerate(terms(W,t)))
    assert S.degree(W,t)==3
    return M.det(),P.as_expr(),Bz,Rz,W

def mesh(emit=False):
    D,P,Bz,Rz,W=exact()
    # Exact Sturm isolation and then outward substitution and sign isolation.
    si=F.intervals(eps=S.Rational(1,10**205))
    assert len(si)==2 and all(m==1 for _,m in si)
    (a,b),m=si[0]
    assert S.Rational(1053,1000)<a<b<S.Rational(1054,1000)
    Z=bn(str(a),str(b))
    cv=lambda f: val([cast(v)for v in terms(f,z)],Z)
    assert cv(P).abs_lower()>ar("1e-8")
    rpoly=[cv(v)for v in terms(Rz,x)]
    wpoly=[cv(v)for v in terms(W,t)]
    rough=[bisection(rpoly,l,u)for l,u in ((".092",".093"),(".269",".270"),(".443",".444"),(".794",".795"))]
    W0=bisection(wpoly,".187",".188")
    nz(val([i*v for i,v in enumerate(wpoly) if i],bn(".187",".188")))
    h=ar("4/5")
    horizons=[h,h/2,h*Z,h*W0]
    rough=[h*r for r in rough]
    S0=[Z0]+rough+horizons
    for i,a in enumerate([*S0,ONE]):
        for b in S0[:i]:
            assert (a-b).abs_lower()>ar(".021")
    if emit:
        print("exact middle 3+2 gate: primitive quartic",F.as_expr())
        print("original 3 by 3 e determinant",D,"; guarded z original affine pivot",cv(P).str(16))
        print("four physical rough roots",*[u.str(18)for u in rough])
        print("physical h,e,z,w",*[u.str(18)for u in horizons])
    return rough,horizons
if __name__=="__main__":mesh(True)
