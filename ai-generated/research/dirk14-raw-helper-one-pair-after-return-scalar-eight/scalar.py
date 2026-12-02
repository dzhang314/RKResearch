#!/usr/bin/env python3
"""Exact continuous guarded Q5 branch and old orientation, then literal scalar weights."""
from fractions import Fraction as F
from flint import arb, arb_poly, ctx
ctx.dps=230

def q(x):return arb(str(x))
O,I=q(0),q(1)
X=arb_poly([O,I])
def sn(a):
    if a>0:return 1
    if a<0:return -1
    raise AssertionError(("non-strict interval",a))
def near(a):
    assert a.is_finite() and 0 in a and abs(a)<q("1e-44"),a
def box(a,b):
    a,b=F(a),F(b)
    return arb(str((a+b)/2),str((b-a)/2))
def hull(xs):
    f=X**0
    for x in xs:f*=X-x
    return f
def Ji(f,j=0):return (f*X**j).integral()(1)
def at(f,j):return f[j]if j<len(f) else O
def fit(xs,ys):
    f=X*0
    for i,(x,y) in enumerate(zip(xs,ys)):
        h=hull([z for j,z in enumerate(xs)if j!=i])
        f+=h*(y/h(x))
    return f
def bound(x,a,b):
    assert q(a)<x<q(b),(x,a,b)
def locate(P,a,b,uniform=False):
    a,b=F(a),F(b)
    L=sn(P(q(a)));assert sn(P(q(b)))==-L
    sn(P.derivative()(box(a,b)))
    for i in range(460):
        if b-a<F("1e-126"):break
        r=(a+b)/2
        y=P(q(r))
        if 0 in y:
            assert uniform
            break
        if sn(y)==L:a=r
        else:b=r
    if uniform:assert b-a<F("1e-83"),(a,b)
    return box(a,b)
def Q5(A):
    a=-A
    lead=1716*a+4290
    sn(lead)
    return arb_poly([-13*a-35,260*a+685,-1560*a-4040,
                     3900*a+9960,-4290*a-10830,lead])*(1/lead)
G6=arb_poly([q(s)for s in ["1/429","-9/143","75/143","-25/13","45/13","-3","1"]])
def orient(xa,xb):
    s,t=1-xb,1-xa
    return s**4*(7*t*t-7*t*s+2*s*s)*G6(t)-t**4*(7*s*s-7*t*s+2*t*t)*G6(s)

A0=F("2.5154066053426333973778011125229073617064341604043998596238382992164640395141829407420104678744249013160253393078263668531229323598899606")
rad=F("1e-97")
def actual(report=False):
    lo,hi=A0-rad,A0+rad
    boxes=[("-3.488","-3.486"),(".11999",".12001"),(".36275",".36276"),(".64774",".64776"),(".88475",".88478")]
    rays=[]
    for x in [lo,hi]:
        K=Q5(q(x))
        aa,bb=[locate(K,*b)for b in boxes[2:4]]
        assert 0<aa<bb<1
        rays.append(sn(orient(aa,bb)))
    assert rays[0]*rays[1]==-1
    A=box(lo,hi)
    K=Q5(A)
    roots=[locate(K,*b,True)for b in boxes]
    xa,xb=roots[2:4]
    bound(xa,".362752",".362755");bound(xb,".647744",".647747")
    s,a=1-xb,(1-xa)/(1-xb)
    bound(a,"1.80905","1.80906");bound(s,".35225",".35226")
    near(orient(xa,xb))
    Q6=(X-1)*K
    D=A*A-12*(3*A*A-15*A+q("225/13"))
    assert D>0
    W=(A-D.sqrt())/6
    bound(W,"-.391","-.390")
    Z=(A-W)/5
    S=(4*A+W)/5
    var=W*(5*W-2*S)/4
    assert var>0
    u0=(var/10).sqrt()
    m=S/4
    x0,x1,e,x3=m-2*u0,m-u0,m+u0,m+2*u0
    assert e>0
    r,u,v,z,w=x1/e,x3/e,x0/e,Z/e,W/e
    B5=hull([e,x1,x3,x0,Z])
    near(B5[4]+A);near(B5[3]-(A*A-3*A+q("45/13")))
    near(5*B5[3]-(A-W)*(2*A+3*W))
    F0=hull([e,x1,x3,x0])
    S0= -F0[3]
    near(4*Z-S0+W);near(F0[2]-(S0-W)*(3*S0+5*W)/8)
    if report:
        print("Original old orientation crosses on a unique simple Q5-root branch and five distinct real Q5 roots have strict boxes.")
        print("The moved real quartet pays both original H leading gates and the old weighted/anchor clock assignments.")
    x=[O,e,x1,x3,x0,Z,I,xb,xa,roots[0],roots[1],roots[4]]
    assert len(x)==12
    for j,y in enumerate([*x,W]):
        for z0 in [*x,W][:j]: assert abs(y-z0)>q(".0064"),(y,z0)
    L=hull(x);R7=X*Q6
    for j in range(4):near(Ji(R7,j))
    near(Ji(R7*B5));near(Ji(R7*B5,1))
    for j in range(13):near(at(L,j)-at(R7*B5,j))
    C=[Ji(hull([y for k,y in enumerate(x)if k!=i]))for i in range(12)]
    for j in range(1,6):near(C[j]-C[1])
    sn(C[1])
    wgt=[b/L.derivative()(y)for b,y in zip(C,x)]
    for m0 in wgt:sn(m0)
    for j in range(14):near(sum((p*y**j for p,y in zip(wgt,x)),O)-I/(j+1))
    err=sum((p*y**14 for p,y in zip(wgt,x)),O)-I/15
    sn(err);near(err+Ji(L,2))
    phi=lambda y:2+y
    for y in [*x,W]:sn(phi(y/e))
    hr=r**3/(36*(r-1));kap=hr*(r-w)/(r*phi(r))
    sn(kap)
    U=kap*C[1]
    B2=(X-1)*(X-xb)
    psi=hull([*x[:6],*x[8:],W])
    Hc=lambda y:U*y*phi(y/e)/(B2(y)*psi.derivative()(y))
    xi=Hc(W);sn(xi)
    hy=lambda y:kap*y*phi(y)/(y-w)
    for i,y in enumerate([I,r,u,v,z],1):near(wgt[i]*hy(y)-Hc(x[i]))
    if report:print("All twelve signed scalar masses live, 14 exact scalar moments, five actual H cardinals, strict size-15 scalar defect.")
    return locals()

if __name__=="__main__":
    actual(True)
