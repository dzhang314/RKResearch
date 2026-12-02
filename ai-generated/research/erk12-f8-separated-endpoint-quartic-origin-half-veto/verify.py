"""Exact half-ratio dispatch for the true after-three scalar zero."""
from math import prod
from sympy import QQ, Poly, factor, cancel
from sympy.polys.fields import field
from flint import fmpz_mpoly_ctx

def nodal(xs,F):
    p=[F(1)]
    for x in xs:
        q=[F(0)]+p
        for i,v in enumerate(p):
            q[i]-=x*v
        p=q
    return p

def original(F,w,g,h,x):
    t=F(1)/2
    N=[F(1),t,w]; C=[F(1),g,h]
    ds=[prod(n-v for j,v in enumerate(N)if i!=j)for i,n in enumerate(N)]
    I=lambda p,y:sum(q*p(n)*y*prod(y-v for j,v in enumerate(N)if j!=i)/(n*ds[i])
                     for i,(n,q) in enumerate(zip(N,C)))
    V=lambda i,y:y**4/4-sum(v for j,v in enumerate(N)if j!=i)*y**3/3+prod(v for j,v in enumerate(N)if j!=i)*y*y/2
    P=lambda y:sum(V(i,y)/(C[i]*ds[i])for i in range(3))
    L=lambda y:sum(N[i]*V(i,y)/(C[i]*ds[i])for i in range(3))
    K=lambda y:(1+t+w)*y**4/4-(t+w+t*w)*y**3/3+t*w*y*y/2-y**5/5
    C0=x**3*(x-1)*(x-t)*(x-w)
    e=[(p(x)*I(q,x)-q(x)*I(p,x))/C0 for p,q in [(P,L),(P,K),(L,K)]]
    return P,L,K,I,e

def active_zero():
    F,w,g,h=field('w g h',QQ)
    t=F(1)/2
    G=lambda y:(1+t)*y**3/3-t*y*y/2-y**4/4
    U=lambda y:-t*y*y/4+(2*t-1)*y**3/12
    x=[F(1),t,w];a=[F(1),g,h]
    I=lambda P:sum(b*P(v)*prod(-u/(v-u)for j,u in enumerate(x)if i!=j)
                   for i,(b,v) in enumerate(zip(a,x)))
    Z=lambda y:(-(y-t)/4+g*(y-1)/8)/(1-t)  # true affine cofactor of f
    c=(Z(w)/(h*w)+t/2-(2*t-1)*w/4)/((w-1)*(w-t))
    assert I(U)-c*I(G)==-(-g+4*h*w*w)*(g*w-g+h*w-2*w+1)/(32*h*(w-1)*(2*w-1)**2)
    print('Original fourth gate at active zero: exactly two half-ratio branches')

def fourth_receiver():
    F,w,g,x=field('w g x',QQ)
    G,W,X=map(lambda a:a.as_expr(),(g,w,x))
    M=fmpz_mpoly_ctx.get(['g','w','x'])
    def fl(e):
        q=Poly(e,G,W,X)
        assert all(c.q==1 for _,c in q.terms())
        return M.from_dict({m:int(c)for m,c in q.terms()})
    h=g/(4*w*w)
    _,_,_,_,E=original(F,w,g,h,x)
    a,b,c=[Poly(e.numer.as_expr(),X)for e in E]
    R=fl(a.as_expr()).resultant(fl(b.as_expr()),'x')
    d=fl(W*G*(G-1)*(G-4)**2*(W-1)**3*
         (4*G*G*W-5*G*G-6*G*W+8*G+8*W))
    assert R.primitive()[1]==d.primitive()[1] or R.primitive()[1]==-d.primitive()[1]
    assert factor(a.as_expr().subs(G,1)-
                  3*(2*W+1)*(2*W*X-W-X))==0
    assert factor(b.as_expr().subs(G,4)-240*X*(W-1)**2)==0
    v=G*(5*G-8)/(4*G*G-6*G+8)
    A,C=[cancel(a.nth(i).subs(W,v))for i in (1,0)]
    assert factor(A-G*(G-4)**2*(G-1)**2*(5*G-8)/(2*G*G-3*G+4)**2)==0
    z=3*G/(2*(G-1))
    assert cancel(-C/A)==z
    assert factor(c.as_expr().subs(W,v).subs(X,z)-
                  6*G*G*(G-4)**2*(G+2)**3/((G-1)**2*(2*G*G-3*G+4)**2))==0
    assert v.subs(G,-2)==1 and v.subs(G,QQ(8,5))==0
    _,_,_,_,E=original(F,w,g,2-g+(g-1)/w,x)
    a,b,_=[e.numer.as_expr()for e in E]
    assert factor(a+(G-2)*(G-1)*X)==0
    assert factor(b.subs(G,2)+32*X)==0
    print('Exact original fourth-nonzero crosses leave only constant ratios or the guarded nonconstant family')

def fifth_receiver():
    F,w,z=field('w z',QQ);o=F(1);t=o/2;h=o/(4*w*w);x=w/(2*w-1)
    gx=(2*w-1)**2*(6*w+1)/(4*w*w*(6*w-5))
    P,L,K,I,_=original(F,w,o,h,z)
    assert P(x)==w**3*(6*w-5)/(2*(2*w-1)**4)
    assert I(P,x)==w*(6*w+1)/(8*(2*w-1)**2)
    assert all(gx*f(x)==I(f,x)for f in (P,L,K))
    assert Poly(I(P,z).numer.as_expr(),z.as_expr()).degree()<=2
    N=[o,t,w,x]; G=[o,o,h,gx]
    ds=[prod(n-v for j,v in enumerate(N)if j!=i)for i,n in enumerate(N)]
    R=[sum(p/(g*d)for p,g,d in zip(q,G,ds))for q in
       zip(*(nodal(N[:i]+N[i+1:],F)for i in range(4)))]
    assert R[-1]==6*(2*w-1)*(2*w+1)/((w-1)**2*(6*w+1))
    B=nodal(N,F)
    D=[-a/R[-1]for a in R[:3]]
    P0=[F(0)]+R[:3]
    P0=[a-b*R[-1]for a,b in zip(P0,B)]
    E=[a-P0[-1]*b/R[-1]for a,b in zip(P0[:3],R)]
    def ev(p,y):
        return sum(a*y**i for i,a in enumerate(p))
    for n,g in zip(N,G):
        assert ev(R,n)==1/g
        assert n**3==ev(D,n)+ev(R,n)/R[-1]
        assert n/g==ev(E,n)+P0[-1]*ev(R,n)/R[-1]
    A=lambda y:sum(a*y**(i+2)/(i+2)for i,a in enumerate(D))-y**5/5
    C=lambda y:sum(a*y**(i+2)/(i+2)for i,a in enumerate(E))
    Q=z**3*(z-1)*(z-t)*(z-w)*(z-x)
    assert A(z)*I(C,z)-C(z)*I(A,z)==-Q*(2*w*z-w-z)/(20*(w-1))
    print('The two genuine fifth-nonzero primitive reads force v=x in the nonconstant family')

if __name__=='__main__':
    active_zero()
    fourth_receiver()
    fifth_receiver()
