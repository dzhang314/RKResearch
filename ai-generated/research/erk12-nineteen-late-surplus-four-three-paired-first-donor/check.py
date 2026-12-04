"""Complete bivariate projection and rational saturation (requires python-flint)."""
from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from math import isqrt
def run(p):
    assert all(p % n for n in range(2,isqrt(p)+1))
    k=fq_default_ctx(p,24,'q'); C=fq_default_poly_ctx(k); X=C.gen(); Z=C.zero(); F=lambda n:k(int(n)%p)
    def exact(f,g):
        q,r=divmod(f,g); assert r.is_zero();return q
    def integ(f): return C([F(0)]+[v/(i+1) for i,v in enumerate(f.coeffs())])
    def ip(xs,vs):
        t=Z
        for i,(x,v) in enumerate(zip(xs,vs)):
            a=C([v])
            for j,y in enumerate(xs):
                if j!=i:a=a*(X-y)/(x-y)
            t+=a
        return t
    def resultant(f,g):
        a,b=f.degree(),g.degree()
        if min(a,b)<0:return F(0)
        if not b:return g[0]**a
        if a<b:return (-1)**(a*b)*resultant(g,f)
        r=f%g
        if r.is_zero():return F(0)
        return (-1)**(a*b)*g[b]**(a-r.degree())*resultant(g,r)
    def homres(f,g,cap=3):
        a,b=f.degree(),g.degree()
        if max(a,b)<cap:return F(0)
        assert max(a,b)==cap
        v=resultant(f,g)
        if a<cap:v*=((-1)**cap*g[cap])**(cap-a)
        if b<cap:v*=f[cap]**(cap-b)
        return v
    def interp_seq(vs):
        new=list(vs)
        out=Z; step=C.one()
        for i in range(len(vs)):
            if i:step=step*(X-i+1)/i
            out+=new[0]*step
            new=[b-a for a,b in zip(new,new[1:])]
        return out
    fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    base=[F(i) for i in range(p) if fixed(F(i)).is_zero()]
    rms=lambda f:[r for r,rep in f.roots() for _ in range(rep)]
    H=X**2*(2-X);w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
    assert len(base)==5
    dims=[0,0]; collisions=[0,0]; rootchecks=[0,0]
    for beta,eps in permutations(base,2):
        rho=-C.one()
        for r in base:
            if r!=beta and r!=eps: rho*=X-r
        for mode in (0,1):
            ss=rms(rho(2*X)+4*rho) if not mode else [beta/2]
            assert len(ss)==(1 if mode else 3) and all(v!=u for i,v in enumerate(ss) for u in ss[:i])
            for s in ss:
                P=rho(s*X)/rho(s)
                Ss=[beta/s] if not mode else [z for z in rms(P-H) if z!=1]
                assert len(Ss)==(2 if mode else 1) and all(v!=u for i,v in enumerate(Ss) for u in Ss[:i])
                for S in Ss:
                    dims[mode]+=1
                    assert S not in [F(0),F(1),F(2)]
                    a,b=(F(2),S) if not mode else (S,F(2))
                    J2=(X-1)*(X-a); J=J2*(X-b); G=X*(X-a)*(X-b)
                    K0=w0+F(5)/4*X**2*(X-2)**2*(X-S);K1=w1+F(5)/4*(X-2)*(X-S)
                    line=ip([F(1),a],[F(0),w1(a)+w0(a)/P(a)])
                    B=exact(K0+(K1-line)*P,J2)
                    qb0=(line(b)-w1(b))/w0(b);qb1=J2(b)/w0(b)
                    assert B.degree()<=3
                    Z8=[exact(X**(i+1)-P,X-1) for i in range(3)]
                    parts=[]
                    for N in (G,X*G,X**2*G,-K0):
                        I=integ(N)
                        c0=ip([F(1),a,b],[-I(F(1)),-I(a)/P(a),-qb0*I(b)])
                        c1=ip([F(1),a,b],[F(0),F(0),-qb1*I(b)])
                        D=exact(-I-P*c0-B*c1,J)
                        assert max(B.degree(),D.degree())<=3
                        T0=exact(I+P*c0,J2);T1=exact(P*c1,J2);T2=P*(X-b)
                        parts.append((T0,T1,T2,D))
                    def matrix(y):
                        yy=[exact(P(y)*f+B(y)*h+D(y)*j,X-y) for f,h,j,D in parts]
                        z=[t(y) for t in Z8]
                        K=[z[0]*yy[1]-z[1]*yy[0],z[0]*yy[2]-z[2]*yy[0],z[1]*yy[2]-z[2]*yy[1]]
                        assert all(t.degree()<=3 for t in yy)
                        return yy,K
                    def get(y):
                        yy,K=matrix(y)
                        return [homres(yy[3],t) for t in K]+[homres(yy[3],K[0]+K[1]+K[2])]
                    # Bidegrees (3,2) and (3,4) give resultant degree at most 18.
                    vals=[get(F(i)) for i in range(21)]
                    rs=[interp_seq([r[i] for r in vals[:19]]) for i in range(len(vals[0]))]
                    assert all(t(F(m))==vals[m][i] for i,t in enumerate(rs) for m in (19,20))
                    common=rs[0]
                    for t in rs[1:]:common=common.gcd(t)
                    q=exact(B*P(b)-P*B(b),X-b)
                    assert q.degree()==2 and q.gcd(P).degree()==0
                    assert (common%(P**2*q)).is_zero()
                    reduced=[exact(t,P**2*q) for t in rs]
                    gout=reduced[0]
                    for g in reduced[1:]:gout=gout.gcd(g)
                    assert gout.degree()==0 and max(t.degree() for t in reduced)==10
                    assert common.degree()==8
                    rr=rms(q)
                    assert len(rr)==2 and rr[0]!=rr[1]
                    for y in rr:
                        collisions[mode]+=1
                        YY, KK=matrix(y)
                        assert all((u%(X-b)).is_zero() for u in YY)
                        low=[exact(t,X-b) for t in [YY[3]]+KK]; assert max(t.degree() for t in low)==2
                        gl=low[0]
                        for u in low[1:]:gl=gl.gcd(u)
                        assert gl.degree()==0
                        rootchecks[mode]+=1
    assert dims==[60,40] and collisions==rootchecks==[120,80]
    print("split prime",p,"candidate prefix dimensions",*dims,"old-clock quadratic components",*collisions)
    print("all degree-18 projections reduce by P^2 Q; full remaining degree 10 has no common root")
for prime in (653,1021):
    run(prime)
print("second distinct model row impossible in both first-model orientations; earlier peer is the donor")
