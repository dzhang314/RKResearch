"""Original rank-one cubic ingress and saturated singular third contact."""
from math import prod
from sympy import QQ, Poly, sqrt
from sympy.polys.fields import field
from flint import fmpz_mpoly_ctx

def at(F,a,gen,value):
    gs=[value if v==gen else v for v in F.gens]
    def ev(p):
        return sum((F(c)*prod(q**i for q,i in zip(gs,exps))
                    for exps,c in p.items()),start=F(0))
    return ev(a.numer)/ev(a.denom)

def actual_rank():
    F, s, t, b, g = field('s t b g', QQ)
    old = F(-1)/2
    a = s*s/2
    z = (t*t/2-b)/s
    fs, ft = old*a, old*b
    es, et = a-s**3/3, b+z*s*s-t**3/3
    gs, gt = a-s**4/4, b+z*s**3-t**4/4
    assert es*ft-et*fs == s*s*(t*t*(3*s-2*t)-2*s*b)/24
    B = t*t*(3*s-2*t)/(2*s)
    z, ft, et, gt = [at(F,v,b,B) for v in (z, ft, et, gt)]
    ell = (4*s-6)/3
    assert et==ell*ft and es==ell*fs
    assert z==t*t*(t-s)/(s*s)
    F0=(t*fs-s*g*ft)/(t-s)
    assert F0==t*(g*t*(3*s-2*t)-s*s)/(4*(t-s))
    l0, l1 = -t/2, (2*t-s)/(4*s)
    assert l0*s+l1*s*s==fs and l0*t+l1*t*t==ft
    LF0=l1*ell+2*(l0+l1)
    LFt=z*fs
    assert LF0==-(s+t)/3 and at(F,LFt,t,3*s/2)==-9*s**3/32
    intercept=lambda u,v:(t*u-s*v)/(t-s)
    I=intercept(F(0),LFt/ft)
    assert I == -s*s/(3*s-2*t)
    assert LF0-I == t*(2*t-s)/(3*(3*s-2*t))
    G0=(s+t)*ell-2*(1-s)*(1-t)
    gd=G0-intercept(gs/fs,gt/ft)
    assert gd == -s*t*(5*s-4*t)/(3*(3*s-2*t))
    assert at(F,gd,t,s/2)==-s*s/4
    print('Actual rank-one cubic becomes rank three at grade four, also at vanishing f(t)')

def original_probes(F,t,w,g,h,x):
    o=F(1)
    ns=[o,t,w]; q=[o,g,h]
    sep=lambda i:prod((ns[i]-u for j,u in enumerate(ns) if i!=j),start=o)
    I3=lambda p,y:sum(q[i]*p(c)*y*prod((y-u for j,u in enumerate(ns)if j!=i),start=o)/(c*sep(i)) for i,c in enumerate(ns))
    V=lambda i,y:y**4/4-sum(v for j,v in enumerate(ns)if i!=j)*y**3/3+prod((v for j,v in enumerate(ns)if i!=j),start=o)*y*y/2
    P=lambda y:sum(V(i,y)/(q[i]*sep(i))for i in range(3))
    L=lambda y:sum(ns[i]*V(i,y)/(q[i]*sep(i))for i in range(3))
    K=lambda y:(1+t+w)*y**4/4-(t+w+t*w)*y**3/3+t*w*y*y/2-y**5/5
    C=x**3*(x-1)*(x-t)*(x-w)
    El=(P(x)*I3(L,x)-L(x)*I3(P,x))/C
    Ek=(P(x)*I3(K,x)-K(x)*I3(P,x))/C
    Lk=(L(x)*I3(K,x)-K(x)*I3(L,x))/C
    return tuple(z.numer.as_expr() for z in (El,Ek,Lk))

def singular_third():
    F,w,h,x=field('w h x',QQ)
    t=w*(3*w-4)/(2*(2*w-3))
    g=-4*(w-1)*(2*w-3)/(w*(w-2)*(3*w-4)**2)
    G=lambda u:(1+t)*u**3/3-t*u*u/2-u**4/4
    I=lambda u:G(F(1))*u*(u-t)/(1-t)+g*G(t)*u*(u-1)/(t*(t-1))
    assert G(w)==0 and I(w)==0
    W,H,X=map(lambda a:a.as_expr(),(w,h,x))
    E=original_probes(F,t,w,g,h,x)
    coeff=[Poly(v,X) for v in E]
    assert [p.degree() for p in coeff]==[1,2,2]
    M=fmpz_mpoly_ctx.get(['w','h','x'])
    m,n,p=M.gens()
    def fl(e):
        d=Poly(e,W,H,X)
        assert all(c.q==1 for _,c in d.terms())
        return M.from_dict({a:int(c)for a,c in d.terms()})
    A,B=[fl(coeff[0].nth(i)) for i in (1,0)]
    c0,c1,c2=[fl(coeff[2].nth(i)) for i in range(3)]
    L=6*n*m**4-33*n*m**3+58*n*m*m-32*n*m+3*m*m-12*m+10
    Q=6*m*m-21*m+16
    Z=3*m*m-6*m+2
    V=(m**3*(m-2)**2*(3*m-4)*n**3
        +2*m**3*(m-2)*(2*m-3)*n*n+m*(4*m*m-9*m+4)*n)*Q+6*(m-2)*(m-1)**2
    R=fl(E[0]).resultant(fl(E[1]),'x')
    # Check the whole numerator, not a factor list or generic degree count.
    D=n*(3*m-4)*(m-1)**2*m*m*(2*m-3)**2*(m-2)**4*L*V
    assert R == -8*D
    assert divmod(A*m+B,L)[1].is_zero()
    A0=A.resultant(B,'h')
    assert A0==6*m**6*(m-2)**8*(m-1)**4*(2*m-3)**4*(3*m-4)**3*Z
    R2=V.resultant(c2*B**2-c1*A*B+c0*A**2,'h')
    assert R2==746496*Q*Z**2*(2*m-3)**6*(3*m-4)**7*m**18*(m-1)**18*(m-2)**28
    assert divmod(V-6*(m-2)*(m-1)**2,Q)[1].is_zero()
    print('Exact cleared x/h resultants leave only 3w^2-6w+2 on the original live chart')
    # Reduction at one primitive root certifies both conjugate specializations.
    r=1-sqrt(3)/3
    K=QQ.algebraic_field(r)
    J=Poly(3*W*W-6*W+2,W)
    def rem(c): return K.from_sympy(Poly(c,W).rem(J).eval(r))
    def hp(a):
        a=Poly(a,H)
        return Poly.from_dict({i:rem(c) for i,c in a.terms()},H,domain=K)
    def xp(a):
        a=Poly(a,X)
        return Poly.from_dict({i:rem(c) for i,c in a.terms()},X,domain=K)
    a=hp(coeff[0].nth(1));b=hp(coeff[0].nth(0))
    h1=Poly(H-1,H,domain=K)
    assert a.gcd(b).monic()==h1
    assert xp(E[1].subs(H,1)).monic()==Poly(X-r,X,domain=K)
    aa,bb=coeff[0].nth(1),coeff[0].nth(0)
    clear=coeff[2].nth(2)*bb**2-coeff[2].nth(1)*aa*bb+coeff[2].nth(0)*aa**2
    def sx(f):
        return sum((int(c)*W**i*H**j*X**k for (i,j,k),c in f.to_dict().items()),start=0)
    assert hp(sx(V)).gcd(hp(clear)).monic()==h1
    print('Both conjugate remaining fibres close: h=1 loses EL slope and forces x=w in original EK')

if __name__=='__main__':
    actual_rank()
    singular_third()
