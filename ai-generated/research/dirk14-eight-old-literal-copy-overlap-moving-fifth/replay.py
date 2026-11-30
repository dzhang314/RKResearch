"""Two genuinely moving early controls in the shared-copy chronology."""
import sys
from pathlib import Path
import sympy as S
from flint import arb as B, ctx
ctx.dps=80
D=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(D/"dirk14-paid-high-reverse-eleven"))
import exact_tower as F
Q=S.Rational
r,u=S.symbols("r u")
dom=S.QQ.frac_field(r,u)
K=dom.convert
R,U=map(K,(r,u))
Y=F.Poly(K,[0,1])
ex=lambda a:dom.to_sympy(a)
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
    assert common==Y*(Y-z) and g4.div(common).deg()==gh.div(common).deg()==0
    assert ex(z).subs({r:Q(3,2),u:2})==Q(42,23)
    assert E4(z)==Eh(z)==0
    hz=hs(z)
    rr+=[[p.J()(z)+s(p)*hz for p in c]+[K(0)]]
    xx+=[z]; h+=[hz]; g+=[K(0)]
    C=fit(xx[2:],[(dot(rr[i],[x**5 for x in xx])-xx[i]**6/6)/h[i] for i in range(2,5)])
    Rm=fit(xx[2:],[dot(rr[i],[x*h0 for x,h0 in zip(xx,h)])/h[i] for i in range(2,5)])
    for i,a in enumerate(rr):
        assert len(a)==i+1
        x,gi,hi=xx[i],g[i],h[i]
        actual=[dot(a,[x0**j if j else K(1) for x0 in xx]) for j in range(6)]
        assert actual==[x,x*x/2,x**3/3+gi,x**4/4+K(Q(3,2))*gi+lam*hi,
                        x**5/5+K(Q(9,5))*gi+P(x)*hi,x**6/6+2*gi+C(x)*hi]
        assert dot(a,g)==gi/2+hi
        assert dot(a,h)==Q1(x)*hi
        assert dot(a,[x*h0 for x,h0 in zip(xx,h)])==Rm(x)*hi
    print("Five actual causal rows, 45 original low reads, and exact common fifth over Q(r,u).")
    return xx,h,rr,d,P,Q1,C,Rm,E4,Eh,common
def uniform(data):
    xx,h,rr,d,P,Q1,C,Rm,E4,Eh,common=data
    bb=lambda a:B(str(a))
    ip=lambda p:[(m,bb(c)) for m,c in S.Poly(p,r,u,domain=S.QQ).terms()]
    def ev(p,v,w):
        return sum(c*v**i*w**j for (i,j),c in p)
    def rf(x):
        p,q=S.fraction(ex(x))
        return ip(p),ip(q)
    def nz(x):
        assert 0 not in x,x
        return x
    def ab(p,v,w):
        a,b=p
        return ev(a,v,w)/nz(ev(b,v,w))
    vals=[*xx,*h,d,*[x for a in rr for x in a],*P.c,*Q1.c,*C.c,*Rm.c,*E4.c,*Eh.c,*common.c]
    D={S.fraction(ex(p))[1] for p in vals}
    ds=[ip(d) for d in D if d!=1]
    for i in range(10):
        ra,rb=Q(1499,1000)+Q(i,5000),Q(1499,1000)+Q(i+1,5000)
        y=bb((ra+rb)/2)+B(0,bb((rb-ra)/2).upper())
        for j in range(10):
            ua,ub=Q(1999,1000)+Q(j,5000),Q(1999,1000)+Q(j+1,5000)
            z=bb((ua+ub)/2)+B(0,bb((ub-ua)/2).upper())
            for p in ds:nz(ev(p,y,z))
            c=[ab(rf(x),y,z) for x in xx]
            assert all(abs(a-b)>B("0.1") for i,a in enumerate(c) for b in c[:i])
            for x in h[2:]+[d]:nz(ab(rf(x),y,z))
    print("Uniform independent real controls r in [1.499,1.501], u in [1.999,2.001]; all actual divisors, h guards, and gaps >0.1.")

if __name__=="__main__":
    uniform(moving())
