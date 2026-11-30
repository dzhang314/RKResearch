"""Real analytic eight-variable chart for the literal delayed-repeat ninth."""
import sys
from math import comb
from pathlib import Path
from types import SimpleNamespace

from sympy import Rational as Q

RESEARCH=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(RESEARCH/"dirk14-twenty-polar-root-diagnostic"))
import chart
chart.DIM=8
from chart import D,P,B,Mx,ctx,dp,fit,guard,hull,nz,prod,rat
chart.X= X=P([0,1])
chart.O=P([1])

ctx.dps=180
I,Z=D(1),D(0)


def solve(A,b):
    S=Mx([[x.v for x in row] for row in A])
    nz(S.det())
    lhs=S.solve(Mx([[x.v] for x in b]))
    ds=[]
    for k in range(chart.DIM):
        rhs=[b[i].ds[k]-sum(t.ds[k]*u for t,u in zip(A[i],lhs))
             for i in range(len(A))]
        ds.append(list(S.solve(Mx([[v] for v in rhs]))))
    return [D(v,[x[i] for x in ds]) for i,v in enumerate(lhs)]


def vals(x,g,n):
    return solve([[t**i for t in x]for i in range(n)],g)


def moment(p):
    return p.J()(I)


def geom(a,s):
    c=list(map(Q,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
    coeffs=[sum(c[j]*comb(j,k) for j in range(k,7))*(-1)**k/(k+1) for k in range(7)]
    l1=(7*a*a-7*a+2)/210
    la=a**5*(2*a*a-7*a+7)/210
    foot=sum((rat(m.p,m.q)*s**j for j,m in enumerate(coeffs)),Z)
    guard(foot)
    eq=sum((rat(m.p,m.q)*(la-l1*a**(j+1))*s**j for j,m in enumerate(coeffs)),Z)
    Ph=hull([I,1-s,1-a*s])
    return Ph,eq


def early(r,u,v,eps):
    l=r*r-4*r*u+u*u
    z=-r*u*(r+u)/l
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    hz=-r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(36*(r-1)*l**4)
    lab=[r,u,z,v]
    for j,t in enumerate([Z,I,*lab]):
        for b in [Z,I,*lab][:j]:
            guard(t-b)
    h=[hr,hu,hz]
    p0=X*fit(lab[:3],[a/t for a,t in zip(h,lab)])
    M4=X*hull(lab[:3])
    p=p0+eps*M4
    hv=p(v)
    h.append(hv)
    V=fit(lab[:2],[p.J()(t)/a for t,a in zip(lab[:2],h[:2])])
    W=fit(lab,[(X*p).J()(t)/a for t,a in zip(lab,h)])
    # These two smooth residuals are equivalent to the real early equations
    # on the indicated branch, before any scalar quadrature is used.
    E=(p.J()(v)-hv*V(v))/M4(v)
    S=V(I)*(X*p).J()(I)-W(I)*p.J()(I)
    hd=(p.J()(I)-(X*p).J()(I))/(V(I)-W(I))
    guard(hd)
    la=3*(r-1)*(r-2)
    guard(la)
    absr=[Z,I,r];absu=[Z,I,r,u]
    A=vals(absr,[r,r*r/2,r**3/3],3)
    A1=vals(absu,[u,u*u/2,u**3/3,u**4/4+la*hu],4)
    P0=fit([r,u],[(dp(A,[t**4 for t in absr])-r**5/5)/hr,
                   (dp(A1,[t**4 for t in absu])-u**5/5)/hu])
    Q0=fit([r,u],[dp(A,[Z,Z,hr])/hr,dp(A1,[Z,Z,hr,hu])/hu])
    K=(X-v)*M4
    C=fit(lab,[-K.J()(t)/a for t,a in zip(lab,h)])-la*K[3]-P0*K[4]+6*K(I)
    guard(C[3])
    T=lambda p:la*p[3]+P0*p[4]+C*p[5]
    R=W+T(X*p)-6*p(I)
    nodes=[I,*lab];amps=[hd,*h]
    U=X*hull(nodes)
    p0=p+K*((hd-p(I))/K(I))
    p1=(X*p0-U*p0[5]).cut(5)
    return SimpleNamespace(E=E,S=S,nodes=nodes,amps=amps,T=T,kap=6*hd,
                           la=la,P=P0,Q=Q0,C=C,R=R,p0=p0,p1=p1)


def cofactor_quotient(P0,t,n):
    # Finite synthetic division, valid for all t as the divided difference
    # (P0(X)-P0(t))/(X-t), even before a root equation is imposed.
    return P([sum((P0[j]*t**(j-i-1) for j in range(i+1,n+1)),Z)
              for i in range(n)])


def circuit(r,u,v,eps,a,s,eta,w):
    H=early(r,u,v,eps)
    Phi,old=geom(a,s)
    W=X*Phi
    wt=[moment(W*X**i) for i in range(10)]
    Gm=[[wt[i+j] for j in range(4)]for i in range(4)]
    base=solve(Gm,[-q for q in wt[4:8]])
    ell=[t/(h*prod(t-q for j,q in enumerate(H.nodes) if j!=i))
         for i,(t,h) in enumerate(zip(H.nodes,H.amps))]
    m=[eta**j * dp(ell,[t**j for t in H.nodes]) for j in range(6)]
    Y=solve(Gm,m[:4])
    c4,c5=[-wt[j+4]-dp(base,wt[j:j+4]) for j in (4,5)]
    A4,A5=[dp(Y,wt[j:j+4])-m[j] for j in (4,5)]
    al=c4/A4
    guard(al)
    L=P([q+al*t for q,t in zip(base,Y)]+[I])
    E=hull([eta*t for t in H.nodes])
    Fw=cofactor_quotient(L,w,4)
    y=w/eta;h=w*eta**3*al/moment(W*E*Fw)
    guard(h)
    E0=h-H.p0(y);E1=y*h-H.p1(y)
    V0=h*(H.Q+H.kap-H.T(H.p0))(y)-H.p0.J()(y)
    V1=h*(H.R+H.kap-H.T(H.p1))(y)-H.p1.J()(y)
    guard(E0)
    low=[H.E,H.S,old,al*A5-c5,L(w),V0*E1-V1*E0]
    ht=X*fit([*H.nodes,y],[h/t for h,t in zip([*H.amps,h],[*H.nodes,y])])
    M=X*hull([*H.nodes,y])
    n=ht[6]
    m=(ht[5]-n*M[6])/n
    d=X-m
    f=(n*M-d*ht).cut(5)
    ell=f[5]
    C=(H.R-m*H.Q+H.kap*(1-m)+H.T(f)).cut(3)
    fl=(f*C-d*f.J()).quo(M)
    t=-fl[0]/(ell*C[3])
    guard((t-m)*M(t)*t)
    h0=-f(t)/(t-m)
    guard(h0)
    tx=eta*t
    chw=Fw(tx)
    qp=cofactor_quotient(Fw,tx,3)
    mch=moment(W*E*(X-w)*qp)
    dht=h0*mch-tx*eta**3*al
    pstar=P([Z,*solve([[moment(Phi*X**(i+j))for j in range(1,6)]for i in range(5)],
                       [-moment(Phi*X**(i+6))for i in range(5)]),I])
    # The actual p-star pairing determines this cubic on the paid branch.
    u0=H.nodes[:4]
    rs=fit(u0,[pstar(eta*t)/h for t,h in zip(u0,H.amps[:4])])
    gH=n*rs(m)+ell*(t-m)*rs[3]
    return SimpleNamespace(low=low,c=chw,ampl=dht,ah=gH,t=t,tx=tx,h=h,h0=h0,
                           L=L,Fw=Fw,eta=eta,alpha=al,L2=qp,Eq=E,Phi=Phi,H=H,
                           pstar=pstar,rs=rs,f=f,n=n,m=m,ell=ell,CC=C)


def var(v,k):
    return D(v,[B(int(i==k)) for i in range(chart.DIM)])


def mat(A):
    return Mx([[x for x in row]for row in A])
