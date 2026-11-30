"""Exact-enclosure later signed-repeat opening."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dirk14-twenty-polar-root-diagnostic"))
from chart import B, D, X, dp, dsum, fit, guard, hull, prod, qb, rat
def ingress(r,z,w,sg):
    g1=rat(1,6);g2=-g1;dg=g2-g1
    la=3*(r-1)*(r-2)
    u=qb(r+1,r*(r-4),r*r,sg[4])
    hr=r**3/(36*(r-1))
    hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
    hd=-(2*r-u)*(10*r*u-5*r-5*u+3)/(18*(r-1)*(r*r*u+4*r*r+r*u*u-13*r*u+4*u*u))
    for a in [hr,hu,hd]:guard(a)
    ns=[D(1),r,u]
    # Actual physical orientation 0,1,r,u,1,z.
    R=[D(0),D(1),r,u,D(1),z]
    G=[D(0),g1,D(0),D(0),g2,D(0)]
    H=[D(0),D(0),hr,hu,hd,D(0)]
    A=[[D(0)]*6 for _ in range(6)]
    A[1][1]=rat(1,2);A[1][0]=rat(1,2)
    A[2][1]=6*hr;A[2][2]=r/2-6*hr/r;A[2][0]=r-A[2][1]-A[2][2]
    def cards(xs):
        return [X*hull(xs[:i]+xs[i+1:])/(t*prod(t-b for b in xs[:i]+xs[i+1:]))
                for i,t in enumerate(xs)]
    ps=cards(ns)
    al=[p.J()(u)+la*hu*p[3] for p in ps]
    A[3][:4]=[u-dsum(al),*al]
    B0=fit([r,u],[(dp(A[i],[y**4 for y in R])-R[i]**5/5)/H[i] for i in [2,3]])
    Q0=fit([r,u],[dp(A[i],H)/H[i] for i in [2,3]])
    al=[p.J()(D(1))+g2*(p[2]+rat(3,2)*p[3])+la*hd*p[3] for p in ps]
    az=(g2/2+hd-g1*al[0])/dg
    A[4][:5]=[1-dsum(al),al[0]-az,al[1],al[2],az]
    def row(z):
        ps=cards([*ns,z])
        ba=[p.J()(z) for p in ps]
        df=[la*p[3]+B0(z)*p[4] for p in ps]
        def spl(s,g,y0):
            mv=(g-g1*s[0])/dg
            return [y0-dsum(s),s[0]-mv,s[1],s[2],mv,s[3]]
        return spl(ba,D(0),z),spl(df,D(1),D(0))
    aa,dd=row(z)
    hz=qb(dd[-1],dp(dd[:-1],H[:-1])+aa[-1]-Q0(z),dp(aa[:-1],H[:-1]),sg[0]);guard(hz)
    H[-1]=hz
    A[-1]=[a+h*hz for a,h in zip(aa,dd)]
    inds=[2,3,4,5]
    CC=fit([R[i] for i in inds],[(dp(A[i],[y**5 for y in R])-R[i]**6/6-2*G[i])/H[i] for i in inds])
    RR=fit([R[i] for i in inds],[dp(A[i],[y*h for y,h in zip(R,H)])/H[i] for i in inds])
    kap=-hd/dg
    U4=[D(1),r,u,z]
    p1=X*fit(U4,[(H[i]+kap*G[i])/R[i] for i in [1,2,3,5]])
    M1=X*hull(U4)
    TT=lambda f:la*f[3]+B0*f[4]+CC*f[5]
    V=(Q0+kap-TT(p1)).cut(1)
    W=RR+kap-TT(X*p1)
    AP=X*V-W
    a0=(p1.J()-p1*V).quo(M1,True)[0]
    bp=(X*p1).J()-p1*W
    bp=bp.quo(M1,True)-X*a0
    Q5=(a0*AP+bp*V).cut(3)
    v=qb(Q5[3],Q5[2],Q5[1],sg[1])
    guard(v)
    et=-bp(v)/AP(v)
    hv=p1(v)+et*M1(v)
    guard(et);guard(hv)
    guard(M1(v))
    M6=M1*(X-v)
    P1=p1+et*M1;P2=X*p1+et*v*M1
    DW=P2.J()-X*P1.J()
    EW=TT(P2)-X*TT(P1)+(X-1)*kap+X*Q0-RR
    CW=TT(P1)-kap-Q0
    a=EW(w)
    b=DW(w)-P1(w)*a-et*M6(w)*CW(w)
    c=-P1(w)*DW(w)-et*M6(w)*P1.J()(w)
    hw=qb(a,b,c,sg[2]);guard(hw);guard(M6(w))
    pr=[D(1),r,u,z,v,w]
    hh=[hd/2,hr,hu,hz,hv,hw]
    p=X*fit(pr,[h/y for y,h in zip(pr,hh)])
    L6=hull(pr);M=X*L6
    n=p[6];m=(p[5]-n*M[6])/n;d=X-m
    f=(n*M-d*p).cut(5)
    ell=f[5];guard(ell)
    rj=[p,-f,-d*f,(-d*d*f+ell*M).cut(6)]
    L=[fit(pr,[v.J()(u)/h for u,h in zip(pr,hh)]) for v in rj]
    C=L[1].cut(3);alpha=ell*C[3];guard(alpha)
    ff=(f*C-d*f.J()).quo(M,True).cut(1)
    t=-ff[0]/alpha
    guard(t);guard(M(t));guard(d(t));guard(f(t))
    eta1=-n/d(t);h1=-f(t)/d(t)
    R0=L[2]-d*C
    jf=f.J();j2f=jf.J()
    B1=(p*C+jf).quo(M,True).cut(2)
    BB0=(p*R0-j2f).quo(M,True)
    S0=(n*R0-d*BB0).cut(3)
    delta=-L[2][5]
    mu=-S0(t)/(t*S0(t)+(f(t)/t)*delta)
    U=1+mu*X;guard(U(t))
    RP=(U*R0+mu*L6*delta).cut(5)
    BP=U*BB0+mu*delta*p.quo(X,True)
    W2=(RP*B1-C*BP).cut(4)
    Q2=W2.quo(X*(X-t),True)
    t2=qb(1,Q2[1]/Q2[2],Q2[0]/Q2[2],sg[3]);guard(t2);guard(M(t2));guard(t2-t);guard(U(t2))
    h2=U(t2)*j2f(t2)/RP(t2)
    guard(h2)
    ys=[*pr,t,t2];hs=[*hh,h1,h2]
    for i,y in enumerate(ys):
        guard(U(y))
        for z0 in ys[:i]:guard(y-z0)
    return ys,hs,U,RP,C,f,d,M,t,t2,(R,G,H,A,B0,Q0,CC,RR,la,v,w,hv,hw)
