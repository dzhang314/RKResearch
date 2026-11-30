"""The generic causal seventh with exact FLINT multivariate rational functions."""
import sys
from pathlib import Path
from flint import fmpq as Q
from rational_field import K,r,u,w
D=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(D/"dirk14-paid-high-reverse-eleven"))
import exact_tower as F
R,U=r,u
Y=F.Poly(K,[0,1])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def fit(xs,ys):return F.fit(K,xs,ys)
def hull(xs):return F.hull(K,xs)
def card(xs):
    H=hull(xs);P=[H.div(Y-y) for y in xs]
    return [p.divc(p(y)) for p,y in zip(P,xs)]
def norm(p):return p.divc(p.lc())
def gcd(p,q):
    while q:p,q=q,divmod(p,q)[1]
    return norm(p)

def moving():
    xx=list(map(K,[0,1,R,U]))
    g=list(map(K,[0,Q(1,6),0,0]))
    r0=card(xx[:3])
    rr=[[K(0)],[K(Q(1,2)),K(Q(1,2))],[p.J()(R) for p in r0]]
    h=[K(0),K(0),rr[-1][1]/6]
    lam=3*(R-1)*(R-2)
    assert (dot(rr[-1],[x**3 for x in xx])-R**4/4)/h[-1]==lam
    c=card(xx)
    s=lambda a:lam*a[3]
    d=6-s(c[1])
    h+=[c[1].J()(U)/d]
    rr+=[[p.J()(U)+h[-1]*s(p) for p in c]]
    P=fit(xx[2:],[(dot(rr[i],[x**4 for x in xx])-xx[i]**5/5)/h[i] for i in (2,3)])
    Q1=fit(xx[2:],[dot(rr[i],h)/h[i] for i in (2,3)])
    assert [P.deg(),Q1.deg()]==[1,1]
    H=hull(xx)
    p0=Y**4-H
    p1=fit(xx,h)
    hs=c[1].J().divc(d)
    E4=(-H.J()+hs*(s(p0)-P))
    Eh=(p1.J()+hs*(s(p1)-Q1))
    ordinary=hull(xx[:1]+xx[2:])
    g4,gh=E4.div(ordinary),Eh.div(ordinary)
    common=gcd(g4,gh)
    z=-R*U*(R+U)/(R*R-4*R*U+U*U)
    assert common==Y*(Y-z)
    print("Exact generic two-parameter fifth",flush=True)
    return xx,h,rr,d,P,Q1,E4,Eh,common
def full():
    xs,h,rr,den,P,Q1,E4,Eh,G=moving()
    z=-R*U*(R+U)/(R*R-4*R*U+U*U)
    assert not E4(z) and not Eh(z)
    l0=card(xs)
    lam=3*(R-1)*(R-2)
    sx=lambda p:lam*p[3]
    hz=l0[1].J()(z)/den
    rr += [[p.J()(z)+hz*sx(p) for p in l0]+[K(0)]]
    xs += [z]
    h+=[hz]
    print("Actual independently moving r,u and common no-self fifth",flush=True)
    vv=K(w)
    l1=card(xs)
    q=fit(xs,h)
    T4=lambda p:lam*p[3]+P(vv)*p[4]
    e=6-T4(l1[1])
    hd0,hd1=l1[1].J()(vv)/e,-l1[1](vv)/e
    c=q.J()(vv)+hd0*(T4(q)-Q1(vv))
    b=hd1*(T4(q)-Q1(vv))+hd0-q(vv)
    a=hd1
    L=F.Field(K,-b/a,-c/a,'d6')
    ds=L.gen
    y=F.Poly(L,[0,1])
    sv=lambda p:F.Poly(L,p.c)
    xs=list(map(L,xs))+[L(vv)]
    h=list(map(L,h))
    h6=L(hd0)+ds*L(hd1)
    h+=[h6]
    row=[L(p.J()(vv))+h6*L(T4(p))-ds*L(p(vv)) for p in l1]+[ds]
    assert L(a)*ds**2+L(b)*ds+L(c)==0
    rr=[[L(t) for t in rr0] for rr0 in rr]+[row]
    c0=F.fit(L,xs[2:],[(dot(rr[i],[z**5 for z in xs])-xs[i]**6/6)/h[i] for i in range(2,6)])
    r0=F.fit(L,xs[2:],[dot(rr[i],[x*y for x,y in zip(xs,h)])/h[i] for i in range(2,6)])
    print("Actual sixth quadratic with independent physical w, C,R interpolated",flush=True)
    hull6=F.hull(L,xs)
    l2=[hull6.div(y-x).divc(hull6.div(y-x)(x)) for x in xs]
    p0=F.fit(L,xs,h)
    p1=F.fit(L,xs,[a*b for a,b in zip(xs,h)])
    P,Q1=sv(P),sv(Q1)
    Ts=lambda p=p0:F.Poly(L,[L(lam)*p[3]])+P*p[4]+c0*p[5]
    d7=6-Ts(l2[1])
    gg=list(map(L,[0,Q(1,6),0,0,0,0]))
    for i,u0 in enumerate(xs):
        h0,g0=h[i],gg[i]
        assert len(rr[i])==i+1
        expect=[u0,u0*u0/2,u0**3/3+g0,u0**4/4+Q(3,2)*g0+L(lam)*h0,
                u0**5/5+Q(9,5)*g0+P(u0)*h0,
                u0**6/6+2*g0+c0(u0)*h0]
        assert [dot(rr[i],[v**j for v in xs]) for j in range(6)]==expect
        assert dot(rr[i],gg)==g0/2+h0
        assert dot(rr[i],h)==Q1(u0)*h0
        assert dot(rr[i],[v*h for v,h in zip(xs,h)])==r0(u0)*h0
    def E(p,q):return d7*p.J()+l2[1].J()*(Ts(p)-q)
    HH=F.hull(L,[xs[0],*xs[:1],*xs[2:]])
    assert HH.deg()==6
    e0,e1=E(p0,Q1),E(p1,r0)
    P0,P1=e0.div(HH),e1.div(HH)
    assert P0.deg()==2 and P1.deg()==3
    print("First 54 exact reads, actual ordinary-contact factors, and both reduced literal seventh residuals verified.",flush=True)
    aa,bb=P0[2],P0[1]
    dd,ee=P1[3],P1[2]
    G=F.Poly(L,[ee*aa-dd*bb,dd*aa])
    assert P1*(aa*aa)==P0*G
    print("Generic true seventh common quadratic, exact fraction-free quotient identities",flush=True)
    pr=lambda p:p.a.at(Q(3,2),Q(2),Q(6,5))-Q(9,50)*p.b.at(Q(3,2),Q(2),Q(6,5))
    A,B,C=pr(P0[2]),pr(P0[1]),pr(P0[0])
    assert A!=0 and B/A==-Q(46762,315) and C/A==Q(78708,315)
    print("Specializes to the original live seventh quadratic.",flush=True)
if __name__=="__main__":
    full()
