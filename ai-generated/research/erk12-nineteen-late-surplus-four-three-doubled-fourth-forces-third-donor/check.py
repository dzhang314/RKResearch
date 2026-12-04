"""One splitting prime checks all fixed components and the two reduced projective projections."""
from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from math import isqrt
def run(p):
    assert all(p % n for n in range(2,isqrt(p)+1))
    k=fq_default_ctx(p,2,'q'); C=fq_default_poly_ctx(k); X=C.gen(); Z=C.zero(); F=lambda n:k(int(n)%p)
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
    assert len(base)==5 and fixed.degree()==5
    counts=[]
    def mixed(f,g,n,m):
        a,b=f.degree(),g.degree()
        if a<n and b<m:return F(0)
        assert a<=n and b<=m
        v=resultant(f,g)
        if a<n:v*=((-1)**m*g[m])**(n-a)
        if b<m:v*=f[n]**(m-b)
        return v
    for beta,eps in permutations(base,2):
        comp=[r for r in base if r!=beta and r!=eps]
        rho=-C.one()
        for r in comp:rho*=X-r
        s=beta/2; P=rho(s*X)/rho(s);b=F(2);v=(F(1)-beta)/2
        pv=rho(1-v*X); E=exact(4*pv-pv(2)*X*(3*X**2-15*X+20),X-2)((1-X)/v)
        assert E.degree()==2 and not rho(s).is_zero()
        head=exact(P-H,X-1)
        aa=rms(head)
        assert head.degree()==2 and len(aa)==2 and aa[0]!=aa[1] and all(a not in [F(0),F(1),b] for a in aa)
        for a in aa:
            J2=(X-1)*(X-a);J=J2*(X-b)
            line=ip([F(1),a],[F(0),w1(a)+w0(a)/P(a)])
            B=exact(w0+(w1-line)*P,J2)
            qb0=(line(b)-w1(b))/w0(b);qb1=J2(b)/w0(b)
            assert P.degree()==3 and B.degree()<=3 and not P(a).is_zero() and not w0(b).is_zero()
            parts=[]
            for N in (X**2*(X-2)**2,X**3*(X-2)**2,-w0):
                I=integ(N)
                c0=ip([F(1),a,b],[-I(F(1)),-I(a)/P(a),-qb0*I(b)])
                c1=ip([F(1),a,b],[F(0),F(0),-qb1*I(b)])
                D=exact(-I-P*c0-B*c1,J)
                parts.append((exact(I+P*c0,J2),exact(P*c1,J2),P*(X-b),D))
            def calc(y):
                yy=[exact(P(y)*ef+B(y)*et+D(y)*eu,X-y) for ef,et,eu,D in parts]
                f=yy[2];g=yy[1]-y*yy[0]
                L=[Z,Z,Z]
                for r in comp:
                    j,k=[w for w in comp if w!=r]
                    coeff=r**2*(r-eps)**2
                    term=C([coeff])
                    for u0 in [j,k]:term=term*(u0-s)*(u0-s*a)*(u0-s*y)*(u0-s*X)
                    for i,d in enumerate([j*k,-j-k,F(1)]):L[i]=L[i]+term*d
                a0=L[1]*E[0]-L[0]*E[1];a1=L[2]*E[0]-L[0]*E[2];a2=L[2]*E[1]-L[1]*E[2]
                cg=a0*a2-a1**2
                assert all(v.degree()<=3 for v in yy) and cg.degree()<=4
                return [mixed(f,g,3,3),mixed(f,cg,3,4)]
            vals=[calc(F(i)) for i in range(23)]
            R=[interp_seq([v[j] for v in vals[:n+1]]) for j,n in enumerate((15,20))]
            assert all(r(i)==vals[i][j] for j,r in enumerate(R) for i in (21,22))
            RR=[exact(r,P**2) for r in R]
            assert [r.degree() for r in RR]==[9,14]
            assert RR[0].gcd(RR[1]).degree()==0
            counts.append(1)
    assert len(counts)==40
    print('p =',p,': 20 ordered fixed pairs x 2 other harmonic model clocks')
    print('all 40 pairs of projections lose the forced P(y)^2; degrees 9 and 14, gcd 1')
run(1021)
