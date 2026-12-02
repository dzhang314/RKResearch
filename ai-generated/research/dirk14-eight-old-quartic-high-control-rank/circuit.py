"""Analytic six-variable circuit on the genuinely moved quartic old sheet."""
from hashlib import sha256
from pathlib import Path
import sys
from types import SimpleNamespace
from sympy import Poly as SP, Rational as Q, jacobi, symbols

BASE=Path(__file__).resolve().parents[1]
path=BASE/"dirk14-twenty-polar-root-diagnostic"
pin=path/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="9a8d66ab32221a602329a3ea89b0043aa042e38934a3f2ab59595473691d8789"
for ln in pin.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((path/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(path))
import chart
chart.DIM=6
from chart import D,P,B,Mx,ctx,dp,fit,guard,hull,nz,prod,rat
chart.X=X=P([0,1])
chart.O=P([1])
Z,I=D(0),D(1)

def j(p):return p.J()
def mom(p):return j(p)(I)
def dd(p,t,n):
    return P([sum((p[k]*t**(k-i-1) for k in range(i+1,n+1)),Z)
              for i in range(n)])
def solve(a,b):
    M=Mx([[x.v for x in row] for row in a])
    nz(M.det())
    x=list(M.solve(Mx([[v.v] for v in b])))
    ds=[list(M.solve(Mx([[v.ds[k]-sum(t.ds[k]*y for t,y in zip(row,x))]
                        for v,row in zip(b,a)])))
        for k in range(chart.DIM)]
    return [D(v,[p[i] for p in ds]) for i,v in enumerate(x)]

def head(r,z):
    u=-r*(r+1)/(r*r-4*r+1)
    la=3*(r-1)*(r-2)
    g1,g2=rat(1,6),rat(-1,6)
    de=g2-g1
    hr=r**3/(36*(r-1))
    hd=de*(r-rat(1,2))/la
    hu=u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/(36*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u))
    yy=[Z,I,r,I,u,z]
    gg=[Z,g1,Z,g2,Z,Z]
    hh=[Z,Z,hr,hd,hu]
    for ix,x in enumerate([Z,I,r,u,z]):
        for y in [Z,I,r,u,z][:ix]:guard(x-y)
    for w in (hr,hd,hu,la):guard(w)
    d1=6*hr
    b1=r/2-d1/r
    td=rat(1,2)-de/(r-1)
    tr=de/(r*(r-1))
    d2=(g2/2+hd-g1*td)/de
    rows=[[Z],[rat(1,2),rat(1,2)],[r-d1-b1,d1,b1],
          [1-td-tr,td-d2,tr,d2]]
    S=fit([r,I],[(dp(rows[k],[t**4 for t in yy])-yy[k]**5/5-rat(9,5)*gg[k])/hh[k] for k in (2,3)])
    Q0=fit([r,I],[dp(rows[k],hh)/hh[k] for k in (2,3)])
    def build(x,v,nodes):
        tap=[]
        for i,s in enumerate(nodes):
            L=X*hull(nodes[:i]+nodes[i+1:])/(s*prod(s-y for k,y in enumerate(nodes) if k!=i))
            tap.append(j(L)(x)+v*(la*L[3]+S(x)*L[4]))
        rep=(v-g1*tap[0])/de
        return [x-sum(tap,Z),tap[0]-rep,tap[1],rep,*tap[2:]]
    rows.append(build(u,hu,[I,r,u]))
    def q(v):return dp(build(z,v,[I,r,u,z]),hh+[v])-v*Q0(z)
    c,fp,fm=q(Z),q(I),q(-I)
    a,b=(fp+fm-2*c)/2,(fp-fm)/2
    hz=(-b+(b*b-4*a*c).sqroot())/(2*a)
    guard(hz)
    hh.append(hz)
    rows.append(build(z,hz,[I,r,u,z]))
    ids=(2,3,4,5)
    C=fit([yy[k] for k in ids],[(dp(rows[k],[y**5 for y in yy])-yy[k]**6/6-2*gg[k])/hh[k] for k in ids])
    R=fit([yy[k] for k in ids],[dp(rows[k],[y*v for y,v in zip(yy,hh)])/hh[k] for k in ids])
    guard(C[3])
    TF=lambda p:la*p[3]+S*p[4]+C*p[5]
    kap=-hd/de
    pre=[Z,I,r,u,z]
    M=hull(pre)
    p=fit(pre,[Z,kap*g1,hr,hu,hz])
    V=(Q0+kap-TF(p)).cut(1)
    W=R+kap-TF(X*p)
    f=X*V-W
    a0=(j(p)-p*V).quo(M,True)[0]
    B0=(j(X*p)-p*W).quo(M,True)-X*a0
    q5=(f*a0+B0*V).cut(3)
    assert 0 in q5[0].v
    c,b=q5[1]/q5[3],q5[2]/q5[3]
    v=(-b-(b*b-4*c).sqroot())/2
    for x in pre:guard(v-x)
    d=-B0(v)/f(v)
    hv=p(v)+d*M(v)
    guard(hv)
    P0,P1=p+d*M,X*p+d*v*M
    return SimpleNamespace(nodes=[I,r,u,z,v],height=[hd/2,hr,hu,hz,hv],
        P0=P0,P1=P1,V0=Q0+kap-TF(P0),V1=R+kap-TF(P1),Q=Q0,R=R,kap=kap,T=TF)

q=symbols("q")
Gj=SP(jacobi(6,1,1,2*q-1),q).monic()
jc=[str(Gj.nth(i)) for i in range(7)]
def circuit(ro,r,s,z,eta,w):
    H=head(r,z)
    a=rat(1,2)-(rat(1,8)-rat(3,2)*(rat(1,2)-ro)**2).sqroot()
    foot=a**4*(2*a*a-7*a+7)/(7*a*a-7*a+2)
    G=P([D(B(t))for t in jc])
    old=G(a*s)-foot*G(s)
    guard(G(s))
    xb,ax=1-s,1-a*s
    phi=hull([I,ax,xb]);W=X*phi
    wt=[mom(W*X**i)for i in range(10)]
    gram=[[wt[i+j] for j in range(4)]for i in range(4)]
    b0=solve(gram,[-v for v in wt[4:8]])
    ell=[t/(v*prod(t-q for k,q in enumerate(H.nodes) if k!=i))
         for i,(t,v) in enumerate(zip(H.nodes,H.height))]
    m=[eta**i*dp(ell,[t**i for t in H.nodes]) for i in range(6)]
    VV=solve(gram,m[:4])
    c0,c1=[-wt[i+4]-dp(wt[i:i+4],b0)for i in (4,5)]
    A0,A1=[dp(wt[i:i+4],VV)-m[i]for i in (4,5)]
    alpha=c0/A0
    guard(alpha)
    L=P([x+alpha*y for x,y in zip(b0,VV)]+[I])
    E=hull([eta*t for t in H.nodes])
    L3=dd(L,w,4)
    y=w/eta
    h=w*eta**3*alpha/mom(W*E*L3)
    guard(h)
    E0,E1=h-H.P0(y),h*y-H.P1(y)
    v0,v1=h*H.V0(y)-j(H.P0)(y),h*H.V1(y)-j(H.P1)(y)
    guard(E0)
    low=[old,c1*A0-c0*A1,L(w),v0*E1-v1*E0]
    zrs=[*H.nodes,y]
    p=X*fit(zrs,[v/t for t,v in zip(zrs,[*H.height,h])])
    M=X*hull(zrs)
    n=p[6]
    m=(p[5]-n*M[6])/n
    d=X-m
    f=(n*M-d*p).cut(5)
    ell=f[5]
    C=(H.R-m*H.Q+H.kap*(1-m)+H.T(f)).cut(3)
    fC=(f*C-d*j(f)).quo(M)
    t=-fC[0]/(ell*C[3])
    guard(t*M(t)*(t-m))
    h9=-f(t)/(t-m)
    guard(h9)
    tx=eta*t
    clock=L3(tx)
    amp=h9*mom(W*E*(X-w)*dd(L3,tx,3))-tx*eta**3*alpha
    return SimpleNamespace(low=low,high=[clock,amp],tx=tx,h9=h9,old=a,L3=L3)
def var(x,k):return D(x,[B(int(j==k)) for j in range(chart.DIM)])
def mat(a):return Mx(a)
