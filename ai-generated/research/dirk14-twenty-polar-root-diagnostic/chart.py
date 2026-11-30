"""Analytical moving DIRK14 scaffold with rigorous arithmetic (no root claim)."""
import math
from functools import cache
from flint import arb as B, arb_mat as Mx, ctx
import sympy as Sym
ctx.dps=85

DIM=5
Z=B(0)
class D:
    __slots__="v","ds"
    def __init__(self,v,ds=None):
        if isinstance(v,D):self.v,self.ds=v.v,v.ds
        else:self.v,self.ds=B(v),((Z,)*DIM if ds is None else tuple(ds))
    def __neg__(a):return D(-a.v,(-d for d in a.ds))
    def __add__(a,b):
        if isinstance(b,P):return NotImplemented
        b=D(b);return D(a.v+b.v,(x+y for x,y in zip(a.ds,b.ds)))
    __radd__=__add__
    def __sub__(a,b):
        if isinstance(b,P):return NotImplemented
        return a+-D(b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if isinstance(b,P):return NotImplemented
        b=D(b);return D(a.v*b.v,(x*b.v+a.v*y for x,y in zip(a.ds,b.ds)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=D(b);u=a.v/nz(b.v)
        return D(u,((x-u*y)/b.v for x,y in zip(a.ds,b.ds)))
    def __rtruediv__(a,b):return D(b)/a
    def __pow__(a,n):
        a0=D(1)
        while n>0:
            if n&1:a0=a0*a
            n//=2
            if n:a=a*a
        return a0
    def sqroot(a):
        if not a.v>0:raise ValueError("nonpositive quadratic discriminant",a.v)
        q=a.v.sqrt()
        return D(q,(d/(2*q) for d in a.ds))
    def __repr__(a):return str(a.v)
def nz(v):
    if 0 in v:raise ValueError("unproved nonzero",v)
    return v
def guard(x):return nz(x.v)
def dsum(x):return sum(x,D(0))
def dp(a,b):return dsum(u*v for u,v in zip(a,b))
class P:
    __slots__="c",
    def __init__(self,c):
        self.c=tuple(D(v) for v in c)
    @staticmethod
    def conv(v):return v if isinstance(v,P) else P([v])
    def __getitem__(a,i):
        return a.c[i] if 0<=i<len(a.c) else D(0)
    def __add__(a,b):
        b=P.conv(b);return P(a[i]+b[i] for i in range(max(len(a.c),len(b.c))))
    __radd__=__add__
    def __neg__(a):return P(-v for v in a.c)
    def __sub__(a,b):return a+-P.conv(b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        b=P.conv(b);ds=[D(0)]*(len(a.c)+len(b.c)-1)
        for i,u in enumerate(a.c):
            for j,v in enumerate(b.c):
                ds[i+j]=ds[i+j]+u*v
        return P(ds)
    __rmul__=__mul__
    def __truediv__(a,c):return a*(D(1)/c)
    def __pow__(a,n):
        z=P([1])
        for _ in range(n):z=z*a
        return z
    def J(a):return P([D(0),*(v/(j+1) for j,v in enumerate(a.c))])
    def der(a):return P([j*a.c[j] for j in range(1,len(a.c))] or [D(0)])
    def __call__(a,v):
        r=D(0)
        for u in reversed(a.c):r=r*v+u
        return r
    def cut(a,n):
        # Used only at coefficient cuts proved to be identically zero.
        for v in a.c[n+1:]:
            if 0 not in v.v:raise ValueError("failed proved degree cut")
        return P(a[j] for j in range(n+1))
    def quo(a,b,exact=False):
        b=P.conv(b)
        c=list(a.c);d=len(b.c)-1
        q=[D(0)]*max(1,len(a.c)-d)
        for j in range(len(c)-1,d-1,-1):
            u=c[j]/b[d];q[j-d]=u
            for i in range(d):c[i+j-d]=c[i+j-d]-u*b[i]
        if exact and any(0 not in v.v for v in c[:d]):
            raise ValueError("failed proved remainder")
        return P(q)
    def __repr__(a):return repr(a.c)
X=P([0,1])
O=P([1])
def hull(xs):return math.prod((X-v for v in xs),start=O)
def prod(xs):return math.prod(xs,start=D(1))
def fit(xs,vs):
    assert len(xs)==len(vs)
    return sum((hull(xs[:i]+xs[i+1:])*(v/prod(u-b for b in xs[:i]+xs[i+1:]))
                for i,(u,v) in enumerate(zip(xs,vs))),P([0]))
def qb(a,b,c,sg):
    return (-b+sg*(b*b-4*a*c).sqroot())/(2*a)
def rat(a,b):return D(B(a)/b)

def ingress(r,z,w,sg):
    R=[D(0),D(1),r,D(1)]
    G=[D(0),rat(1,6),D(0),rat(-1,6)]
    dg=G[3]-G[1]
    u=-r*(r+1)/(r*r-4*r+1)
    la=3*(r-1)*(r-2)
    hr=r**3/(36*(r-1));hd=dg*(r-rat(1,2))/la
    hu=u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/(36*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u))
    H=[D(0),D(0),hr,hd]
    A=[[D(0)]*4 for _ in range(4)]
    A[1][1]=rat(1,2);A[2][1]=6*hr;A[2][2]=r/2-6*hr/r
    Dp=rat(1,2)-dg/(r-1)
    Rp=dg/(r*(r-1))
    a3=(G[3]/2+hd-G[1]*Dp)/dg
    A[3][1:4]=[Dp-a3,Rp,a3]
    for i in range(4):
        A[i][0]=R[i]-dsum(A[i][1:])
    B0=fit([r,D(1)],[(dp(A[i],[y**4 for y in R])-R[i]**5/5-rat(9,5)*G[i])/H[i] for i in [2,3]])
    Q0=fit([r,D(1)],[dp(A[i],H)/H[i] for i in [2,3]])
    def row(y,sites):
        ps=[X*hull(sites[:i]+sites[i+1:])/(k*prod(k-d for d in sites[:i]+sites[i+1:]))
            for i,k in enumerate(sites)]
        bb=[p.J()(y) for p in ps]
        vv=[la*p[3]+B0(y)*p[4] for p in ps]
        def spl(s,h,y0):
            g=(h-G[1]*s[0])/dg
            return [y0-dsum(s),s[0]-g,s[1],g,*s[2:]]
        return spl(bb,D(0),y),spl(vv,D(1),D(0))
    au,du=row(u,[D(1),r,u])
    A=[aa+[D(0)]*2 for aa in A]
    A.append([aa+hu*dd for aa,dd in zip(au,du)]+[D(0)])
    aa,dd=row(z,[D(1),r,u,z])
    H.append(hu)
    kz=qb(dd[-1],dp(dd[:-1],H)+aa[-1]-Q0(z),dp(aa[:-1],H),sg[0])
    A.append([a+d*kz for a,d in zip(aa,dd)])
    R.extend([u,z]);G.extend([D(0),D(0)]);H.append(kz)
    inds=list(range(2,6))
    CC=fit([R[i] for i in inds],[(dp(A[i],[y**5 for y in R])-R[i]**6/6-2*G[i])/H[i] for i in inds])
    RR=fit([R[i] for i in inds],[dp(A[i],[y*h for y,h in zip(R,H)])/H[i] for i in inds])
    kap=-hd/dg
    U4=[D(1),r,u,z]
    p1=X*fit(U4,[(H[i]+kap*G[i])/R[i] for i in [1,2,4,5]])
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
    hh=[hd/2,hr,hu,kz,hv,hw]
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

@cache
def jac(j):
    x=Sym.Symbol('X')
    p=Sym.Poly(Sym.jacobi(j,1,1,2*x-1),x)
    return P([D(B(str(p.nth(i)))) for i in range(j+1)])
@cache
def norms(j):return rat(j+1,(2*j+3)*(j+2))
def scalar(v,sg,full=False,live=True):
    r,z,w,s,x3=[D(x,[B(int(i==j)) for i in range(DIM)]) for j,x in enumerate(v)]
    ys,hs,U,RP,C,f,d,M,t,t2,data=ingress(r,z,w,sg)
    Xs=[s*y for y in ys]
    ll=[y*U(y)/(h*prod(y-b for b in ys[:i]+ys[i+1:])) for i,(y,h) in enumerate(zip(ys,hs))]
    ms=[dp(ll,[jac(j)(x) for x in Xs]) for j in range(8)]
    T4=sum((jac(j)*(ms[j]/norms(j)) for j in range(5)),P([0]))
    T3=T4.quo(X-x3)
    I3=(X*(1-X)*hull(Xs)*T3).J()(D(1))
    y=x3/s
    hnorm=x3*s**6/I3
    h3=U(y)*hnorm
    # With h3=U*hnorm the cleared literal determinant has an extraneous
    # entire factor U; retain separately the true pole/amplitude guard.
    e=d(y)*h3+f(y);j=f.J();V=C(y)*h3+j(y);K=RP(y)*hnorm-j.J()(y)
    Delta=((y-t2)*e+V)*K+(y-t2)*V*V
    for zz in [*ys,D(0),1/s]:guard(y-zz)
    if live:guard(U(y));guard(h3)
    fs=[*ms[5:8],T4(x3),Delta]
    if full:return fs,T4,T3,ys,hs,h3,U,RP,C,f,d,M,t,t2,data
    return fs

def mat(fs):
    return Mx([[x for x in v.ds] for v in fs])
