"""Exact quartic-height seventh shape and zero-self return candidates."""
from math import prod
from sympy import CRootOf,Poly,QQ,Rational as Q,resultant,subresultants,symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

def setup(K):
    R,X=ring('X',K)
    o,i=K.zero,K.one
    q=lambda a,b=1:i*a/b
    J=lambda f:R.from_dict({(k+1,):a/(k+1)for (k,),a in f.items()})
    E=lambda f,v:sum((a*(v**k if k else i)for (k,),a in f.items()),o)
    H=lambda ys:prod((X-t for t in ys),start=R.one)
    def fit(y,b):
        return sum((a*H(y[:k]+y[k+1:])/prod((t-w for w in y[:k]+y[k+1:]),start=i)for k,(t,a) in enumerate(zip(y,b))),R.zero)
    return R,X,o,i,q,J,E,H,fit

def early(K,s,t):
    Z,X,o,i,q,J,E,H,fit=setup(K)
    ys=[q(1,2),q(1,5),q(7,10),q(87,100)]
    hs=[q(-1,144),q(4,1125),s,t]
    p=fit([o,*ys],[o,*hs]);M=H([o,*ys])
    V=fit(ys[:3],[E(J(p),y)/h for y,h in zip(ys,hs)])
    F4=E(J(p),ys[-1])-hs[-1]*E(V,ys[-1])
    W=fit(ys,[E(J(X*p),y)/h for y,h in zip(ys,hs)])
    B0=(J(p)-p*V).quo(M)
    B1=(J(X*p)-p*W).exquo(M)
    w=-B0[(0,)]/B0[(1,)]
    F7=E(B1,w)
    return (F4,F7,w,p,V,W,M,ys,hs,(Z,X,o,i,q,J,E,H,fit))

def ingress():
    K,s,t=field('s,t',QQ)
    F4,F7,*_=early(K,s,t)
    a,b=F4.numer.as_expr(),F7.numer.as_expr()
    ss,tt=symbols('s t')
    RR=Poly(resultant(a,b,tt),ss)
    sf=RR.factor_list()[1]
    assert [(x.degree(),m)for x,m in sf]==[(1,4),(3,2),(9,1)]
    G=sf[-1][0].monic()
    ls=G.intervals(eps=Q(1,10**20))
    ii=[i for i,(u,e) in enumerate(ls) if Q('-.0542')<u[0]<u[1]<Q('-.0541')]
    assert len(ii)==1
    sroot=CRootOf(G.as_expr(),ii[0])
    E=QQ.algebraic_field(sroot)
    u=E.unit
    def pol(p):
        p=Poly(p,ss,domain=QQ)
        v=E.zero
        for x in p.all_coeffs():v=v*u+E.from_sympy(x)
        return v
    L=Poly(subresultants(a,b,tt)[-2],tt)
    assert L.degree()==1
    L0,L1=map(pol,(L.nth(0),L.nth(1)))
    assert L1
    v=-L0/L1
    return E,u,v,G,ls[ii[0]][0]

def gates():
    K,s,t,GG,src=ingress()
    F4,F7,w,p,V,W,M,ys,hs,U=early(K,s,t)
    assert not F4 and not F7
    Z,X,o,i,q,J,E,H,fit=U
    Q2,R2=divmod(X*X*p,M)
    V2=fit(ys,[E(J(R2),y)/h for y,h in zip(ys,hs)])
    T=fit(ys,[-E(J(M),y)/h for y,h in zip(ys,hs)])
    B2=(J(R2)-p*V2).exquo(M)
    c=(J(M)+p*T).exquo(M)
    check=E(c*Q2+B2,w)
    assert not check
    yy=ys+[w];hh=hs+[E(p,w)]
    H6=H([o,*yy])
    R=[(X**j*p)%H6 for j in range(3)]
    V0=[fit(yy,[E(J(f),y)/h for y,h in zip(yy,hh)])for f in R]
    assert V0[0].degree()<=2 and V0[1].degree()<=3 and V0[2].degree()<=3
    B=[(J(f)-p*v).exquo(H6)for f,v in zip(R,V0)]
    z1=B[1]*V0[0]-B[0]*V0[1]
    z2=B[2]*V0[0]-B[0]*V0[2]
    GG=z1.gcd(z2).monic()
    assert GG.degree()==2 and not GG.get((0,),o)
    theta=-GG[(1,)]
    assert theta and E(H6,theta) and E(V0[0],theta)
    assert not E(z1,theta) and not E(z2,theta)
    delta=E(B[0],theta)/E(V0[0],theta)
    pstar=E(p,theta)+delta*E(H6,theta)
    assert pstar
    assert all(not (E(bb,theta)-delta*E(vv,theta))for bb,vv in zip(B,V0))
    print("Exact degree-nine shape; all true seventh primitive marks. Zero-self return gcd is Y(Y-theta).")
    return K,theta,yy,hh,pstar,src
