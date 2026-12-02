"""Exact residue calculation for the true cubic-dirty after-three chronology."""
from math import prod, lcm
from sympy import QQ, Poly, factor, symbols
from sympy.polys.fields import field
from flint import fmpz_mpoly_ctx

def small():
    x,u,v,a,b,c,t,w=symbols('x u v a b c t w')
    P=lambda u,v:a*u**3*(2*v-u)/12
    V=lambda u,v:a*u**4*(5*v-3*u)/60
    assert factor(P(u,v)*V(v,u)-P(v,u)*V(u,v))==a*a*u**3*v**3*(u-v)**3/120
    # For an affine reciprocal, and quadratic p with a root at zero,
    # reduce one factor of X first in the latter. These are original P,V.
    P0=a*(-u*x*x/2+x**3/3);V0=a*(-u*x**3/3+x**4/4)
    assert factor(V0-u*P0/2)==a*x*x*(x-u)**2/4
    P0=a*(-u*x*x/3+x**3/4);V0=a*(-u*x**3/4+x**4/5)
    assert factor(V0-3*u*P0/5)==a*x*x*(x-u)**2/5
    P0=a*(x**4/4-2*u*x**3/3+u*u*x*x/2)
    V0=a*(x**5/5-u*x**4/2+u*u*x**3/3)
    assert factor(V0-2*u*P0/5)==a*x*x*(x-u)**3/5
    T,U,Z=a*(b*b+b*c-3*a*c),a*c*(3*c+b),c*c*(3*a+2*b)
    assert factor(T*Z-U*U-a*c*c*(2*b*b-9*a*c)*(a+b+c))==0
    assert factor((a*t*t+b*t+c-t*(3-2*t)).subs(c,1-a-b)-(t-1)*(a*t+a+b+2*t-1))==0
    print('Exact residue Wronskian, repeated and affine root identities, and singular w determinant')

def constant():
    F,t,w,x=field('t w x',QQ)
    o=F(1)
    B=lambda y:-t*y*y/4+(2*t-1)*y**3/12
    G=lambda y:(1+t)*y**3/3-t*y*y/2-y**4/4
    f=lambda y:(-(y-t)/4+t*t*(3-2*t)*(y-1)/4)/(1-t)
    q=[o,t,w]
    I=lambda a,z:sum(a(u)*prod((z-v)/(u-v)for v in q if v!=u)for u in q)
    C=(f(w)/w+t/2-(2*t-1)*w/4)/((w-1)*(w-t))
    assert I(B,F(0))-C*I(G,F(0))==t*(2*t-1)*(t+w+1)/48
    K=lambda y:(1+t+w)*y**4/4-(t+w+t*w)*y**3/3+t*w*y*y/2-y**5/5
    N=[F(0)]+q
    K3=sum(K(u)*prod((x-v)/(u-v)for v in N if v!=u)for u in N)
    assert K(x)-K3==-x*(x-1)*(x-t)*(x-w)*(4*x-1-t-w)/20
    print('Constant reciprocal forces cubic honesty or fourth clock zero')

def moving():
    F,t,w,a,b=field('t w a b',QQ);o=F(1);z=F(0)
    c=1-a-b
    p=[c,b,a]
    def ev(q,x):
        v=z
        for n in reversed(q):v=v*x+n
        return v
    def add(p,q):
        return [(p[i]if i<len(p)else z)+(q[i]if i<len(q)else z)
                for i in range(max(len(p),len(q)))]
    def scale(p,f):
        return [f*x for x in p]
    def mult(p,q):
        r=[z]*(len(p)+len(q)-1)
        for i,b in enumerate(p):
            for j,c in enumerate(q):r[i+j]+=b*c
        return r
    def rem(q):
        q=list(q)
        for k in range(len(q)-1,1,-1):
            x=q[k]/a
            q[k-1]-=x*b;q[k-2]-=x*c
        return q[:2]
    def det(p,q):return p[0]*q[1]-p[1]*q[0]
    def I(p):return [z]+[x/(j+1)for j,x in enumerate(p)]
    D=[-t*w,t+w+t*w,-(1+t+w),o]
    E=[z]+D
    P=I([z]+p);V=I([z,z]+p);K=scale(I(E),-o)
    p0,p1,k,e=map(rem,[P,V,K,E])
    delta=det(p0,p1)
    assert delta==-c**3*(b*b-4*a*c)/(120*a**3)
    kA,kB=det(k,p1)/delta,det(p0,k)/delta
    R=add(add(K,scale(P,-kA)),scale(V,-kB))
    e0=R[5]/a;f0=(R[4]-b*e0)/a
    assert R==mult(p,[z,z,f0,e0])
    xx=-f0/e0
    # Multiplication by E on the two-dimensional residue ring.
    Ex=rem([z]+E)
    Rp=[det(p0,Ex),det(e,p0)]
    Rv=[det(p1,Ex),det(e,p1)]
    M=fmpz_mpoly_ctx.get(['t','w','a','b'])
    syms=[v.as_expr()for v in [t,w,a,b]]
    TS,WS,AS,BS=M.gens()
    CS=1-AS-BS
    def fl(p):
        q=Poly(p.as_expr()if hasattr(p,'as_expr')else p,*syms)
        assert all(n.q==1 for _,n in q.terms())
        return M.from_dict({m:int(n)for m,n in q.terms()})
    def clear(v):
        de=prod(p.denom for p in v)
        vv=[p*F(de)for p in v]
        assert all(p.denom.is_one for p in vv)
        nums=[p.numer.as_expr()for p in vv]
        C=lcm(*(int(Poly(u,*syms).clear_denoms()[0])for u in nums))
        return [fl(x*C)for x in nums]
    N,B=clear([F(xx.numer),F(xx.denom)])
    # Strip only the nonzero physical x² before homogeneous evaluation.
    Cfs=clear(add(mult(P[2:],Rv),scale([z]+mult(V[3:],Rp),-o)))
    d=len(Cfs)-1
    W=sum(q*N**i*B**(d-i)for i,q in enumerate(Cfs))
    T=AS*(BS*BS+BS*CS-3*AS*CS)
    U=AS*CS*(3*CS+BS)
    Z=CS*CS*(3*AS+2*BS)
    S=T*TS*WS+U*(TS+WS)+Z
    Pt=AS*TS**2+BS*TS+CS
    Pw=AS*WS**2+BS*WS+CS
    L=(BS*BS-4*AS*CS)**2*Pt**2*Pw**2*CS**3*AS**15
    q,r=divmod(W,S*L)
    assert r.is_zero() and q.degrees()==(0,0,0,0) and not q.is_zero()
    print('Original fourth match gives the exact single bilinear factor S(t,w)')
    f1=-o/4
    ft=-t*t*(3-2*t)/(4*ev(p,t))
    f0=(t*f1-ft)/(t-1)
    assert f0==-t*((a+2)*t+a+b-1)/(4*ev(p,t))
    f=[f0,f1-f0]
    eta=f0*c/(t*w)
    U0=add(mult(f,p),scale(D,eta))
    assert U0[0]==0
    G=fl(det(rem(I(U0)),e).numer)
    def coeffs(p,j):
        out=[{}for k in range(p.degrees()[j]+1)]
        for ex,cf in p.to_dict().items():
            d=list(ex);d[j]=0;out[ex[j]][tuple(d)]=int(cf)
        return [M.from_dict(s)for s in out]
    Y,X=coeffs(S,1)
    R=coeffs(G,1)
    assert len(R)==3
    original=sum(u*(-Y)**i*X**(len(R)-i-1)for i,u in enumerate(R))
    assert original==-6*AS*BS*((AS+2)*TS+AS+BS-1)*Pt**2*CS**4
    tt,ww,aa,bb=syms
    X0=xx.numer.as_expr().subs(bb,0)
    Z0=3*aa*(aa-1)*(aa*tt*ww+(aa-1)*(tt+ww+1))
    assert factor(3*X0-2*Z0)==0
    print('Actual origin after live w solve forces even reciprocal or cubic honesty; even forces x=0')

if __name__=='__main__':
    small()
    constant()
    moving()
