"""Exact guarded scalar-one pair/degree boundaries, without real scouting."""
from itertools import permutations
from math import lcm
from functools import reduce, lru_cache
import sympy as S
from flint import fmpq as QQ, fmpq_poly as P, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly, fmpz_mpoly_ctx

l,t,X=S.symbols("l t X")
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+Q(5,33)*x-Q(1,132)
H=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
A=-t*t*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
B=-t*t*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
nu=l**3*(6*l*l-15*l+10)
F=S.Poly(S.numer(S.cancel((nu*(G(t)-G(l)*B)-G(l)*A)/(t-l))),l,t,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()
Ds=S.cancel((H(l)*G(t)-H(t)*G(l))/(t-l))
n=lambda x:S.cancel(Ds*(x-l)*G(x)+G(t)*(G(l)*H(x)-H(l)*G(x)))
def prep(e):
    p=S.Poly(e,t)
    return [P([QQ(str(q))for q in reversed(S.Poly(p.nth(i),l).all_coeffs())])for i in range(p.degree()+1)]
FC=prep(F)
forbid=[prep(z)for z in [t,t-1,t-l,G(t),Ds,n(S.Integer(0)),n(S.Integer(1))]]

def saturate(mod):
    class K:
        __slots__=('p',)
        def __init__(self,a=0):self.p=a.p if isinstance(a,K) else (a if isinstance(a,P)else P([a]))%mod
        def __bool__(a):return bool(a.p)
        def __add__(a,b):return K(a.p+K(b).p)
        __radd__=__add__
        def __neg__(a):return K(-a.p)
        def __sub__(a,b):return a+-K(b)
        def __mul__(a,b):return K(a.p*K(b).p)
        __rmul__=__mul__
        def inv(a):
            assert a
            g,s,_=a.p.xgcd(mod)
            assert g.degree()==0
            return K(s/g[0])
        def __truediv__(a,b):return a*K(b).inv()
    Z=K(0); O=K(1)
    def trim(a):
        while a and not a[-1]:a.pop()
        return a
    def dq(a,b):
        a=list(a);r=[Z]*max(0,len(a)-len(b)+1)
        q=b[-1].inv()
        while len(a)>=len(b):
            d=len(a)-len(b); k=a[-1]*q; r[d]=k
            for i,v in enumerate(b):a[i+d]=a[i+d]-v*k
            trim(a)
        return trim(r),a
    def g(a,b):
        while b:a,b=b,dq(a,b)[1]
        if not a:return a
        return [v*a[-1].inv()for v in a]
    f=trim([K(x)for x in FC])
    dg0=len(f)-1;drops=[]
    for j,z in enumerate(forbid):
        h=trim([K(x)for x in z])
        div=g(f,h)
        if len(div)>1:
            dr=0
            while len(div)>1:
                f,rem=dq(f,div)
                assert not rem
                dr+=len(div)-1
                div=g(f,h)
            drops.append((j,dr))
    return [x.p for x in f],dg0,drops

@lru_cache(None)
def qden(p,d):return pow(d%p,-1,p)
def ip(x,p):return int(x.numerator)%p *qden(p,int(x.denominator))%p
def ev0(x,l,p):
    y=0
    for v in reversed(x.coeffs()):y=(y*l+ip(v,p))%p
    return y
def geom(K,l0,t):
    P=fq_default_poly_ctx(K);X=P.gen();e=K(1);l=K(l0)
    G=X**5-(e*5/2)*X**4+(e*25/11)*X**3-(e*10/11)*X*X+(e*5/33)*X-e/132
    H=X**4-2*X**3+(e*4/3)*X*X-(e/3)*X+e/42
    assert not l.is_zero() and l!=1 and not t.is_zero() and t!=1 and t!=l
    d=H(l)*G(t)-H(t)*G(l)
    assert not d.is_zero() and not G(l).is_zero() and not G(t).is_zero()
    ep=(t-l)*G(l)*G(t)/d
    h=l+(t-l)*G(t)*H(l)/d
    N=(X-h)*G+ep*H
    assert not N(0).is_zero() and not N(1).is_zero()
    assert N.gcd(N.derivative()).degree()==0
    M,R=divmod(N,(X-l)*(X-t))
    assert R.is_zero() and M.degree()==4
    return P,X,G,N,M,l,t

def test(p,l,fp):
    # fp is a necessary exact polynomial of t in the given l field,
    # already saturated by its original nonzero factors.
    try:
        assert fp and fp[-1]
        F=nmod_poly(fp,p);lc,fs=F.factor()
        assert F==reduce(lambda a,b:a*b,(R**m for R,m in fs),nmod_poly([int(lc)],p))
    except (ZeroDivisionError,AssertionError,ValueError):return ("tLC",)
    joins=[];n=0;current=None
    for R,m in fs:
        d=R.degree()
        rc=[int(x)for x in R.coeffs()]
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(rc),var="t")
        t=K.gen()
        try:
            assert fq_default_poly_ctx(K)(rc)(t).is_zero()
            s=geom(K,l,t)
            _,f4=s[4].factor()
            e=lcm(*(z.degree()for z,_ in f4))
            if e>1:
                K=fq_default_ctx(p,degree=d*e,var="w")
                rt=fq_default_poly_ctx(K)(rc).roots()
                assert len(rt)==d
                t=rt[0][0]
                s=geom(K,l,t)
            P,X,G,N,M,ell,t=s
            tail=[z for z,m in M.roots()]
            assert len(tail)==4
            Z=K(0);O=K(1)
            NA=X*(X-1)*N
            def I(p):return P([Z]+[v/(i+1)for i,v in enumerate(p.coeffs())])
            def wt(y):
                v,z=divmod(NA,X-y);assert z.is_zero() and not v(y).is_zero()
                return I(v)(O)/v(y)
            alls=[ell,t,*tail]
            ws=[wt(y)for y in alls]
            u0=sum((w*y*G(1-y)for w,y in zip(ws,alls)),Z)
            u1=sum((w*(1-y)*G(1-y)for w,y in zip(ws,alls)),Z)
            g=G(1);nu=ell**3*(6*ell*ell-15*ell+10)
            assert not nu.is_zero() and not u1.is_zero()
            assert u0*N(1)==-u1*N(0)
            dt=g*nu*u1
            nt=-dt+u0*(g*nu-G(ell))
            A0=15*(X-2)**2;N0=12*X*X-45*X+40
            C0=X*N0-2*A0
            K0=3*X*X*N0*N0-15*X*N0*A0+20*A0*A0
            tail=[1-y for y in tail]
            for q,b,s in permutations(tail,3):
                Gq,Gb,Gs=G(q),G(b),G(s)
                J=lambda f: g*(dt+nt*b)*Gb*f(s)-g*(dt+nt*s)*Gs*f(b)+dt*(b-s)*Gb*Gs*f(1)
                D=lambda f:(b-s)*Gb*Gs*f(q)-Gq*((q-s)*Gs*f(b)+(b-q)*Gb*f(s))
                h0=X*(X-1)*(X-s);h=(X-b)*h0
                i0,i1=I(h),I(X*h)
                if not (J(i0)*D(i1)-J(i1)*D(i0)).is_zero():continue
                n+=1
                q0,q1,q2=[J(I(h0*X**i))for i in range(3)]
                pc=X*A0*q2-(X*N0+2*A0)*q1+2*N0*q0
                if pc.degree()!=3:return ("contact_lc",d,e,n)
                rq=120*X*(X-2)*(A0*q1-N0*q0)*(N0-A0)*(N0-A0*s)+N0*N0*K0*(X*q1-2*q0)*(2-X*s)
                rq,rest=divmod(rq,C0)
                assert rest.is_zero()
                gc=pc.gcd(rq)
                if gc.degree()!=0:return ("contact",d,e,n,gc.degree())
            joins.append((d,e))
        except (AssertionError,ValueError,ZeroDivisionError):
            return ("geom",d)
    return tuple(joins),n


def quotient_checks():
    # All generic contact identities, independent of the residue field loops.
    T,s,q0,q1,q2=S.symbols("T s q0 q1 q2")
    D=15*(T-2)**2; N=12*T*T-45*T+40; C=T*N-2*D
    a,b=N/D,2/T
    v=T*a; w=v**3*(3*v*v-15*v+20)/16
    K=3*T*T*N*N-15*T*N*D+20*D*D
    left=a*(a-1)*(a-s)
    right=w*b*(b-1)*(b-s)
    V=[left*a**i-right*b**i for i in range(3)]
    assert S.cancel(V[2]-(a+b)*V[1]+a*b*V[0])==0
    assert S.cancel(left*(V[1]-a*V[0])-right*(V[1]-b*V[0]))==0
    H1=left*(q1-a*q0)-right*(q1-b*q0)
    H2=120*T*(T-2)*(D*q1-N*q0)*(N-D)*(N-s*D)+N*N*K*(T*q1-2*q0)*(2-s*T)
    assert S.cancel(H2-H1*8*D**5*T/(N*(T-2)))==0
    F1=T*D*q2-(T*N+2*D)*q1+2*N*q0
    assert S.Poly(F1,T).degree()==3
    H2,rem=S.div(H2,C,T)
    assert rem==0 and S.Poly(H2,T).degree()==9

def raw_candidates():
    # Two independent exact t-resultants, not computed after reduction.
    cc=fmpz_mpoly_ctx.get(('l','t'))
    def nt(f):
        Z=S.Poly(f,l,t,domain=S.QQ).clear_denoms()[1].primitive()[1]
        return cc.from_dict({k:int(v)for k,v in Z.terms()})
    def res(r):
        a=nt(F).resultant(nt(r),'t')
        assert all(j==0 for i,j in a.to_dict())
        return S.Poly(sum(int(v)*l**i for (i,j),v in a.to_dict().items()),l)
    y=S.symbols("y")
    M=S.Poly(S.cancel(n(y).subs(y,1-X)/((1-X-l)*(1-X-t))),X)
    assert S.cancel(M.nth(4)-Ds)==0
    # For M/d monic, e1=-m3/d,e2=m2/d,e3=-m1/d; B=0 implies A=0.
    a=-8*M.nth(1)*Ds**2+4*M.nth(3)*M.nth(2)*Ds-M.nth(3)**3
    return (S.Poly(F,t).LC(),res(Ds).as_expr(),res(a).as_expr())

if __name__=='__main__':
    assert S.Poly(F,l,t,domain=S.QQ).is_irreducible
    quotient_checks()
    guard=S.Poly(l*(l-1)*G(l),l)
    rec=(((5,1),),
         ((1,4),(4,4),(16,1)),
         ((1,1),(1,12),(4,12),(5,1),(42,1)))
    pivots={
      (0,5):(101,90,3,[],((1,4),(1,4),(1,3)),0),
      (1,16):(109,107,4,[(4,1)],((1,3),(2,4)),0),
      (2,1):(101,44,4,[(3,1)],((1,3),(2,3)),0),
      (2,5):(103,48,4,[],((1,4),(1,2),(2,3)),0),
      (2,42):(101,78,4,[],((1,2),(1,4),(2,1)),4),
    }
    seen=set()
    for j,r in enumerate(raw_candidates()):
        _,fs=S.factor_list(S.Poly(r,l))
        assert tuple((h.degree(),m)for h,m in fs)==rec[j]
        print("exact candidate factors",j,rec[j],flush=True)
        for h,m in fs:
            if guard.rem(h).is_zero:continue
            key=(j,h.degree()); assert key not in seen
            seen.add(key)
            p,x,d,dr,z,k=pivots[key]
            assert bool(S.isprime(p))
            mod=prep(h.as_expr())[0]
            if key==(2,1):assert (mod/mod.leading_coefficient())==P([QQ(-7,30),1])
            pf=nmod_poly([ip(v,p)for v in mod.coeffs()],p)
            assert pf.degree()==h.degree() and pf(x)==0 and pf.derivative()(x)!=0
            f,d0,drop=saturate(mod)
            assert d0==d and drop==dr
            fc=[ev0(v,x,p)for v in f]
            assert fc[-1] and len(fc)-1==d-sum(r for _,r in dr)
            u,k0=test(p,x,fc)
            assert sorted(u)==sorted(z) and k0==k
            print("simple place",key,(p,x),"saturated t degrees",d,drop,
                  "extension blocks",u,"ordered late zeros killed",k,flush=True)
    assert set(pivots)==seen
    print("PASS: all algebraic scalar-one leading, nodal and pair-sum exceptional fibres")
