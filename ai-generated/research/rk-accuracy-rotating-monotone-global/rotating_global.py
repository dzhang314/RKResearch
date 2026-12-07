#!/usr/bin/env python3
"""Matched rotating monotone vector IVPs: certified local channels and exact-flow global transport.

Run: python -B rotating_global.py [full|pilot] [cohort index]
Requires gmpy2 and sympy. No writes; canonical JSON to stdout.
"""
import sys,json,hashlib,math
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
import gmpy2 as g
import sympy as S
Q=g.mpq
Z=g.mpz
K=352
SCALE=Z(1)<<K
P=K+80

class I:
    """Fixed dyadic outward enclosure, integer endpoints times 2^-K."""
    __slots__=('l','u')
    def __init__(self,l=0,u=None):
        if isinstance(l,I) and u is None:self.l,self.u=l.l,l.u;return
        l=Q(l);u=l if u is None else Q(u)
        self.l=Z((l*SCALE)//1);self.u=Z(-((-u*SCALE)//1))
        assert self.l<=self.u
    @classmethod
    def raw(cls,l,u):
        r=object.__new__(cls);r.l=Z(l);r.u=Z(u)
        assert r.l<=r.u
        return r
    def qlo(self):return Q(self.l,SCALE)
    def qhi(self):return Q(self.u,SCALE)
    def mid(self):return Q(self.l+self.u,2*SCALE)
    def rad(self):return Q(self.u-self.l,2*SCALE)
    def upper(self):return Q(max(abs(self.l),abs(self.u)),SCALE)
    def lowerabs(self):return Q(0) if self.l<=0<=self.u else Q(min(abs(self.l),abs(self.u)),SCALE)
    def width(self):return Q(self.u-self.l,SCALE)
    def __add__(self,x):
        x=x if isinstance(x,I) else I(x)
        return I.raw(self.l+x.l,self.u+x.u)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.u,-self.l)
    def __sub__(self,x):return self+(-I(x))
    def __rsub__(self,x):return I(x)+(-self)
    def __mul__(self,x):
        x=x if isinstance(x,I) else I(x)
        a,b,c,d=self.l*x.l,self.l*x.u,self.u*x.l,self.u*x.u
        return I.raw(min(a,b,c,d)>>K,-((-max(a,b,c,d))>>K))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=x if isinstance(x,I) else I(x)
        if x.l<=0<=x.u:raise ArithmeticError('interval division by zero')
        l=min((a*SCALE)//b for a in (self.l,self.u) for b in (x.l,x.u))
        u=max(-((-a*SCALE)//b) for a in (self.l,self.u) for b in (x.l,x.u))
        return I.raw(l,u)
    def __rtruediv__(self,x):return I(x)/self
    def sq(self):
        lo=Z(0) if self.l<=0<=self.u else min(self.l*self.l,self.u*self.u)
        hi=max(self.l*self.l,self.u*self.u)
        return I.raw(lo>>K,-((-hi)>>K))
    def root(self):
        if self.l<0:raise ArithmeticError('negative sqrt enclosure')
        l=g.isqrt(self.l*SCALE);u=g.isqrt(self.u*SCALE)
        return I.raw(l,u+int(u*u<self.u*SCALE))
    def intersect(self,x):
        x=I(x);return I.raw(max(self.l,x.l),min(self.u,x.u))
    def overlap(self,x):return self.l<=x.u and x.l<=self.u
    def as_float(self):return float(self.mid())
    def __repr__(self):return '['+str(self.qlo())+','+str(self.qhi())+']'

def isum(a):
    l=Z(0);u=Z(0)
    for x in a:
        x=x if isinstance(x,I) else I(x);l+=x.l;u+=x.u
    return I.raw(l,u)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),0)
def idot(a,b):return isum(x*y for x,y in zip(a,b))
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[dot(a,b) for b in tr(B)] for a in A]
def im(A,B):return [[idot(a,b) for b in tr(B)] for a in A]
def mv(A,x):return [dot(a,x) for a in A]
def iv(A,x):return [idot(a,x) for a in A]
def sv(a,b):return [x-y for x,y in zip(a,b)]
def av(a,b):return [x+y for x,y in zip(a,b)]
def vs(s,a):return [s*x for x in a]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def n2(v):return isum(x.sq() for x in v)
def norm(v):return n2(v).root()
def infnorm(A):return max(sum(a.upper() for a in r) for r in A)
def positive(x):
    assert x.u>=0
    return I.raw(max(Z(0),x.l),x.u)
def upper_q(a):return max(abs(x) for x in a)
def f2(x):
    with g.context(precision=80):
        return float(g.sqrt(g.mpfr(x)))
def emag(x):return float(x.mid())
def magnitude(v):return float(norm(v).mid())

def directed(fun,z):
    """z exactly representable at P on guarded magnitudes."""
    r=[]
    for mode in (g.RoundDown,g.RoundUp):
        with g.context(precision=P,round=mode):
            v=g.mpfr(z);assert Q(v)==z
            r.append(Q(fun(v)))
    return I(*r)

def sincos(x):
    x=I(x);m=Q((x.l+x.u)//2,SCALE)
    err=max(m-x.qlo(),x.qhi()-m)
    # Unit Lipschitz of both real trig functions.
    e=I(-err,err)
    return directed(g.sin,m)+e,directed(g.cos,m)+e

def expneg(x):
    x=I(x);assert x.l>=0
    # If z>=K, exp(-z)<2^-K.
    def one(z):
        if z>=K:return I.raw(0,1)
        return directed(g.exp,-z)
    a,b=one(x.qhi()),one(x.qlo())
    return I.raw(a.l,b.u)

def roundi(x):
    a,b=g.mpfr(x.qlo()),g.mpfr(x.qhi())
    if a!=b:raise ArithmeticError('ambiguous coefficient RNE')
    return a
def rq(x):
    """Exact dyadic on enclosure grid, nearest midpoint, error accounted separately."""
    return Q((x.l+x.u)//2,SCALE)
def frommp(x):return I(Q(x))
def mpoint(x):
    return g.mpfr(x.mid()) if isinstance(x,I) else g.mpfr(x)

def solve_multi(M,B):
    """Native q-bit pivoted elimination with multiple RHS, no hidden high precision."""
    n=len(M);m=len(B[0]);X=[list(r)+list(b) for r,b in zip(M,B)]
    for j in range(n):
        k=max(range(j,n),key=lambda k:abs(X[k][j]))
        if not X[k][j]:raise ArithmeticError('zero pivot')
        X[j],X[k]=X[k],X[j]
        for k in range(j+1,n):
            if not X[k][j]:continue
            a=X[k][j]/X[j][j];X[k][j]=0
            for l in range(j+1,n+m):X[k][l]=X[k][l]-a*X[j][l]
    U=[[0]*m for _ in range(n)]
    for i in reversed(range(n)):
        for k in range(m):
            U[i][k]=(X[i][n+k]-dot(X[i][i+1:n],[U[j][k] for j in range(i+1,n)]))/X[i][i]
    return U
def solve(M,b):return [r[0] for r in solve_multi(M,[[x] for x in b])]

t=S.Symbol('t')
def fq(x):
    v=S.Rational(x);return Q(int(v.p),int(v.q))
def ieval(a,x):
    v=I(0)
    for z in reversed(a):v=v*x+z
    return v

def tableaux(N,kind):
    L=lambda j:S.legendre(j,2*t-1)
    if kind=='gauss':
        n=N;p=2*N
        pi=S.Poly(L(n)/S.binomial(2*n,n),t)
        Ap=S.zeros(n)
        for j in range(n):
            F=S.rem(S.Poly(t**(j+1)/(j+1),t),pi)
            Ap[:,j]=S.Matrix([F.nth(i) for i in range(n)])
    else:
        n=N+1;p=2*N+int(kind=='radau')
        pi0=S.Poly((L(N+1)-L(N))/S.binomial(2*N+2,N+1),t)
        pi1=S.Poly((L(N)-L(N-1))/S.binomial(2*N,N),t)
        lam=S.Rational(1) if kind=='radau' else S.Rational(2*N+1,N)
        tau=N*(lam-1)/(2*(2*N+1))
        pi=pi0+tau*pi1
        Ap=S.zeros(n)
        for j in range(N):Ap[j+1,j]=S.Rational(1,j+1)
        F=S.Poly((t**(N+1)-pi0.as_expr())/(N+1)+tau*pi1.as_expr()/N,t)
        Ap[:,N]=S.Matrix([F.nth(i) for i in range(n)])
    bp=S.Matrix([[S.Rational(1,j+1) for j in range(n)]])
    # Verify exact B(p), C(q), D(r) in quotient polynomial coordinates.
    pol=lambda j:S.Matrix([S.rem(S.Poly(t**j,t),pi).nth(i) for i in range(n)])
    for j in range(p):assert (bp*pol(j))[0]==S.Rational(1,j+1)
    assert (bp*pol(p))[0]!=S.Rational(1,p+1)
    q=N+int(kind=='radau');r=N
    for j in range(q):assert Ap*pol(j)==pol(j+1)/(j+1)
    H=S.Matrix(n,n,lambda i,j:(bp*pol(i+j))[0])
    for j in range(r):assert pol(j).T*H*Ap==(pol(0)-pol(j+1)).T*H/(j+1)
    M=H*Ap+Ap.T*H-bp.T*bp
    assert M.is_positive_semidefinite is True
    ellp=bp*Ap.inv()
    if kind!='gauss':assert ellp==S.ones(1,n)
    # Independent physical algebraic root isolation.
    rootbox=pi.intervals(eps=S.Rational(1,2**(K+100)))
    assert len(rootbox)==n and all(m==1 for _,m in rootbox)
    c=[I(fq(l),fq(u)) for (l,u),_ in rootbox]
    for j in range(n):
        if pi.eval(0)==0 and c[j].l<=0<=c[j].u:c[j]=I(0)
        if pi.eval(1)==0 and c[j].l<=SCALE<=c[j].u:c[j]=I(1)
    assert c[0].l>=0 and c[-1].u<=SCALE and all(c[j].u<c[j+1].l for j in range(n-1))
    a=[I(fq(pi.nth(j))) for j in range(n+1)]
    di=[(j+1)*a[j+1] for j in range(n)]
    A=[];b=[];ell=[]
    Ap=[[I(fq(Ap[i,j])) for j in range(n)] for i in range(n)]
    bp=[I(fq(bp[j])) for j in range(n)]
    ep=[I(fq(ellp[j])) for j in range(n)]
    for v in c:
        z=[I(0)]*n;z[-1]=I(1)
        for j in reversed(range(1,n)):z[j-1]=a[j]+v*z[j]
        assert (a[0]+v*z[0]).l<=0<=(a[0]+v*z[0]).u
        z=[u/ieval(di,v) for u in z]
        b.append(idot(bp,z));ell.append(idot(ep,z))
        A.append([ieval(iv(Ap,z),w) for w in c])
    A=tr(A)
    if kind!='gauss':
        A[-1]=[x.intersect(y) for x,y in zip(A[-1],b)];b=A[-1][:]
        ell=[I(int(j==n-1)) for j in range(n)]
    assert all(v.l>0 for v in b)
    for a,v in zip(A,c):assert isum(a).overlap(v)
    assert isum(b).overlap(I(1))
    return dict(n=n,p=p,N=N,name=kind+str(N),A=A,b=b,c=c,ell=ell,kind=kind)

def store_method(M,q):
    with g.context(precision=q,round=g.RoundToNearest):
        A=[[Q(roundi(x)) for x in r] for r in M['A']]
        b=[Q(roundi(x)) for x in M['b']]
        c=[Q(roundi(x)) for x in M['c']]
    # Exact rational solve for the stored reconstruction coefficients.
    ell=solve(tr(A),b)
    assert mv(tr(A),ell)==b
    # MPQ division in solve remains exact.
    return dict(n=M['n'],p=M['p'],name=M['name'],A=[[I(x) for x in r] for r in A],
                b=list(map(I,b)),c=list(map(I,c)),ell=list(map(I,ell)),
                Araw=A,braw=b,craw=c,ellraw=ell,kind=M['kind'],N=M['N'])

# Base models: symmetric rotating positive-definite damping, optionally radial cubic.
# Physical D(t)=Q(t) diag(lambda,kappa) Q(t)^T. Every secant Jacobian is SPD.
BASES=[
    ('mild',Q(1,2),Q(2),Q(1,4)),
    ('stiff',Q(1,2),Q(256),Q(2)),
    ('fast-axis',Q(1,2),Q(32),Q(8)),
    ('stress',Q(1,2),Q(4096),Q(2)),
]
Y0=[Q(7,8),Q(-3,4)]

def rot(w,tv):
    s,c=sincos(I(w)*tv)
    return [[c,-s],[s,c]]
def damping(C,tt):
    l,k,w=C[1:4]
    s,c=sincos(I(w)*tt)
    return [[l*c.sq()+k*s.sq(),(l-k)*c*s],[(l-k)*c*s,l*s.sq()+k*c.sq()]]
def native_damping(C,tt):
    l,k,w=map(g.mpfr,C[1:4]);s,c=g.sin_cos(w*tt)
    # sin_cos ordering is sine,cosine.
    return [[l*(c*c)+k*(s*s),(l-k)*c*s],[(l-k)*c*s,l*(s*s)+k*(c*c)]]

@lru_cache(None)
def flow_matrices(base,t0,t1):
    _,l,k,w=base
    dur=t1-t0;assert dur>=0
    if not dur:return [[I(int(i==j)) for j in range(2)] for i in range(2)],[[I(0)]*2 for i in range(2)]
    gap=(I((k-l)**2-4*w*w)).root();assert gap.l>0
    a=(I(l+k)-gap)/2;d=(I(l+k)+gap)/2;assert a.l>0
    L=[[-I(l),I(w)],[-I(w),-I(k)]]
    Pa=[[(L[i][j]+d*int(i==j))/gap for j in range(2)] for i in range(2)]
    Pd=[[int(i==j)-Pa[i][j] for j in range(2)] for i in range(2)]
    ra,rd=expneg(a*dur),expneg(d*dur)
    E=[[ra*x+rd*y for x,y in zip(A,B)] for A,B in zip(Pa,Pd)]
    H=[[I(0) for _ in range(2)] for _ in range(2)]
    for x,F in ((a,Pa),(d,Pd)):
        for y,G in ((a,Pa),(d,Pd)):
            v=x+y
            f=(1-expneg(v*dur))/v
            z=im(tr(F),G)
            H=[[H[i][j]+f*z[i][j] for j in range(2)] for i in range(2)]
    U,V=rot(w,t0),rot(w,t1)
    M=im(im(V,E),tr(U));H=im(im(U,H),tr(U))
    # H is PSD; diagonal intersection tightens harmless roundoff.
    for i in range(2):H[i][i]=positive(H[i][i])
    return M,H

def flow(C,t0,t1,y,jac=False):
    eta=C[4];M,H=flow_matrices(C[:4],t0,t1)
    if t0==t1:
        z=list(map(I,y))
        return (z,M) if jac else z
    y=list(map(I,y))
    z=iv(M,y)
    if not eta:return (z,M) if jac else z
    Hy=iv(H,y);rad=1+2*eta*positive(idot(y,Hy))
    a=1/rad.root();value=vs(a,z)
    if not jac:return value
    J=[[a*M[i][j]-2*eta*a*a*a*z[i]*Hy[j] for j in range(2)] for i in range(2)]
    return value,J

def force(D,Y,eta,interval=False):
    d=iv(D,Y) if interval else mv(D,Y)
    if not eta:return d
    z=n2(Y) if interval else dot(Y,Y)
    return [d[k]+eta*z*Y[k] for k in range(2)]

def stages_rhs(A,D,Y,y,eta,h,interval=False,jac=True):
    n=len(A);Ys=[Y[2*i:2*i+2] for i in range(n)]
    F=[force(D[i],Ys[i],eta,interval) for i in range(n)]
    dd=idot if interval else dot
    R=[Y[2*i+k]-y[k]+h*dd(A[i],[f[k] for f in F]) for i in range(n) for k in range(2)]
    if not jac:return R,F
    G=[]
    for i in range(n):
        v=Ys[i]
        h2=n2(v) if interval else dot(v,v)
        G.append([[D[i][k][l]+eta*(h2*int(k==l)+2*v[k]*v[l]) for l in range(2)] for k in range(2)])
    J=[[int(i==j and k==l)+h*A[i][j]*G[j][k][l] for j in range(n) for l in range(2)]
       for i in range(n) for k in range(2)]
    return R,F,J

def linear_matrix(A,D,h):
    n=len(A)
    return [[int(i==j and k==l)+h*A[i][j]*D[j][k][l] for j in range(n) for l in range(2)]
            for i in range(n) for k in range(2)]

def native_stages(A,D,y,eta,h,q):
    n=len(A);M=linear_matrix(A,D,h);Y=solve(M,y*n)
    if not eta:return Y,'direct',0
    u=g.mpfr(2)**(-q);eta=g.mpfr(eta);last=None
    for it in range(32):
        R,F,J=stages_rhs(A,D,Y,y,eta,h)
        r=upper_q(R);tol=4*u*(1+max(upper_q(Y),upper_q(y)))
        if r<=tol:return Y,'tolerance',it
        E=solve(J,[-x for x in R])
        # Native residual-based backtracking, fixed deterministic choices.
        best=None
        for j in range(12):
            Z1=[a+(g.mpfr(2)**(-j))*b for a,b in zip(Y,E)]
            r1=upper_q(stages_rhs(A,D,Z1,y,eta,h,jac=False)[0])
            if best is None or r1<best[0]:best=(r1,Z1)
            if r1<r:break
        if best[0]>=r:return Y,'stagnated',it
        Y=best[1]
    return Y,'iteration-cap',32

def midmatrix(A):return [[mpoint(x) for x in r] for r in A]
def exact_grid_mp(x):
    z=Q(x)*SCALE
    return Q((z+Q(1,2))//1,SCALE)
def center_inverse(J):
    return [[I(exact_grid_mp(x)) for x in r] for r in solve_multi(J,eye(len(J)))]

def stage_output(M,D,Y,y,eta,h,policy):
    n=M['n']
    if policy=='weighted':
        ys=[Y[2*i:2*i+2] for i in range(n)]
        F=[force(D[i],ys[i],eta,True) for i in range(n)]
        return [I(y[k])-h*idot(M['b'],[x[k] for x in F]) for k in range(2)]
    if M['kind']!='gauss':return list(Y[-2:])
    a=1-isum(M['ell'])
    return [a*y[k]+idot(M['ell'],Y[k::2]) for k in range(2)]

def array_hull(u,v):
    if isinstance(u,I):return I.raw(min(u.l,v.l),max(u.u,v.u))
    return [array_hull(a,b) for a,b in zip(u,v)]

def homotopy(A,D,y,eta,h,seed,target):
    # One contraction box covering the entire coefficient/clock segment.
    U,L=seed
    R,_,J=stages_rhs(A,D,U,list(map(I,y)),eta,h,True)
    alpha=max(x.upper() for x in iv(L,R))
    rho=4*max(alpha,max((a-b).upper() for a,b in zip(U,target)),Q(1,SCALE))
    beta=invdef(L,J)+infnorm(L)*h*infnorm(A)*eta*(12*max(a.upper() for a in U)*rho+6*rho*rho)
    return beta<Q(1,2) and alpha+beta*rho<=rho,beta

def invdef(L,J):
    U=im(L,J)
    return infnorm([[int(i==j)-U[i][j] for j in range(len(U))] for i in range(len(U))])

def certify(M,D,y,eta,h):
    n=M['n'];A=M['A'];D0=D
    with g.context(precision=P):
        AA=midmatrix(A);DD=[midmatrix(d) for d in D];yy=list(map(g.mpfr,y))
        Y,status,it=native_stages(AA,DD,yy,eta,g.mpfr(h),P)
        if status=='iteration-cap':raise ArithmeticError('reference Newton cap')
        # Round center to exact fixed grid (certified residual uses rounded center).
        yc=[exact_grid_mp(v) for v in Y]
        U=list(map(I,yc));R,_,J=stages_rhs(A,D0,U,list(map(I,y)),eta,h,True)
        LL=center_inverse(midmatrix(J))
    alpha=max(v.upper() for v in iv(LL,R));beta0=invdef(LL,J)
    rho=4*max(alpha,Q(1,SCALE))
    beta=beta0+infnorm(LL)*h*infnorm(A)*eta*(12*upper_q(yc)*rho+6*rho*rho)
    if not (beta<Q(1,2)):raise ArithmeticError('reference contraction failed')
    assert alpha+beta*rho<=rho
    YY=[x+I(-rho,rho) for x in U]
    out=stage_output(M,D0,YY,y,eta,h,'weighted')
    if M['kind']!='gauss':out=[a.intersect(b) for a,b in zip(out,YY[-2:])]
    return out,YY,rho,beta,(U,LL)

# For the linear case, precompute verified affine step operator (homogeneous).
def certify_linear(M,D,h):
    n=M['n'];A=M['A'];J=linear_matrix(A,D,h)
    with g.context(precision=P):
        L=center_inverse(midmatrix(J))
    beta=invdef(L,J)
    if not beta<Q(1,2):raise ArithmeticError('linear reference contraction failed')
    out=[]
    for k in range(2):
        Y=iv(L,[I(int(i%2==k)) for i in range(2*n)])
        rho=beta/(1-beta)*max(x.upper() for x in Y)
        Y=[x+I(-rho,rho) for x in Y]
        lhs=stage_output(M,D,Y,[Q(int(j==k)) for j in range(2)],0,h,'weighted')
        if M['kind']!='gauss':lhs=[a.intersect(b) for a,b in zip(lhs,Y[-2:])]
        out.append(lhs)
    return tr(out),beta

def native_step(M,C,tv,h,y,q,policy):
    n=M['n'];eta=C[4]
    with g.context(precision=q,round=g.RoundToNearest):
        A=[list(map(g.mpfr,v)) for v in M['Araw']]
        b=list(map(g.mpfr,M['braw']));c=list(map(g.mpfr,M['craw']))
        yy=list(map(g.mpfr,y));hh=g.mpfr(h);tt=g.mpfr(tv)
        assert list(map(Q,yy))==y
        D=[native_damping(C,tt+hh*u) for u in c]
        Y,st,it=native_stages(A,D,yy,eta,hh,q)
        F=[force(D[i],Y[2*i:2*i+2],g.mpfr(eta)) for i in range(n)]
        weighted=[yy[k]-hh*dot(b,[f[k] for f in F]) for k in range(2)]
        if M['kind']=='gauss':
            el=list(map(g.mpfr,M['ellraw']))
            a=g.mpfr(1)-sum(el)
            rec=[a*yy[k]+dot(el,Y[k::2]) for k in range(2)]
        else:rec=Y[-2:]
        if not all(g.is_finite(v) for v in Y+weighted+rec):raise ArithmeticError('nonfinite native')
        return list(map(Q,weighted if policy=='weighted' else rec)),list(map(Q,Y)),st,it,list(map(Q,weighted)),list(map(Q,rec))

CH=('truncation','coefficient','stage','output')
def compare(x,y):
    # Norm enclosure comparison: exact interval sign, not midpoint.
    if x.u<y.l:return 'smaller'
    if y.u<x.l:return 'larger'
    if x.l==x.u==y.l==y.u:return 'tie'
    return 'unresolved'

DCACHE={};LCACHE={}
def get_damping(M,C,tv,h,tag):
    key=(M['name'],tag,C[:4],tv,h)
    if key not in DCACHE:DCACHE[key]=[damping(C,I(tv)+h*v) for v in M['c']]
    return DCACHE[key],key

def local_linear(M,D,h,key,y):
    if key not in LCACHE:LCACHE[key]=certify_linear(M,D,h)
    U,beta=LCACHE[key]
    return iv(U,list(map(I,y))),beta

def box(v):return [format(v.l,'x'),format(v.u,'x')]

def run_trajectory(M,Mq,C,nstep,q,policy):
    H=Q(1,2);h=H/nstep
    y=Y0[:];base=C[:4];eta=C[4]
    true=flow(C,Q(0),H,list(map(I,Y0)))
    accu={k:[I(0),I(0)] for k in CH};lin={k:[I(0),I(0)] for k in CH}
    sums={k:I(0) for k in CH};atten={k:I(0) for k in CH}
    local_sq={k:I(0) for k in CH};sums['total']=I(0);atten['total']=I(0)
    checks=Counter();maxwidth=Q(0);maxbeta=Q(0);maxrho=Q(0)
    peak=[I(0),I(0)];ratios=defaultdict(list);stops=Counter()
    for j in range(nstep):
        tv=j*h;t1=tv+h
        D,key=get_damping(M,C,tv,h,0)
        Dq,keyq=get_damping(Mq,C,tv,h,q)
        if eta:
            a,ya,rho,beta,seed=certify(M,D,y,eta,h);maxrho=max(maxrho,rho);maxbeta=max(maxbeta,beta)
            b,yb,rho,beta,seedq=certify(Mq,Dq,y,eta,h);maxrho=max(maxrho,rho);maxbeta=max(maxbeta,beta)
            AH=array_hull(M['A'],Mq['A']);DH=[damping(C,I(tv)+h*v) for v in array_hull(M['c'],Mq['c'])]
            okay,_=homotopy(AH,DH,y,eta,h,seed,yb)
            if not okay:okay,_=homotopy(AH,DH,y,eta,h,seedq,ya)
            checks['coefficient_homotopy_'+('certified' if okay else 'unresolved')]+=1
        else:
            a,beta=local_linear(M,D,h,key,y);maxbeta=max(maxbeta,beta)
            b,beta=local_linear(Mq,Dq,h,keyq,y);maxbeta=max(maxbeta,beta)
        y1,Y,st,it,nw,nr=native_step(Mq,C,tv,h,y,q,policy)
        U=list(map(I,Y));YI=list(map(I,y1))
        z=stage_output(Mq,Dq,U,y,eta,h,policy)
        zw=stage_output(Mq,Dq,U,y,eta,h,'weighted')
        zr=stage_output(Mq,Dq,U,y,eta,h,'reconstruction')
        R,_=stages_rhs(Mq['A'],Dq,U,list(map(I,y)),eta,h,True,jac=False)
        r2=isum(Mq['b'][i]*n2(R[2*i:2*i+2]) for i in range(M['n']))
        # Algebraic stored relation z_b+ell*r=z_reconstruction.
        rel=[zw[k]+idot(Mq['ell'],R[k::2]) for k in range(2)]
        assert all(x.overlap(v) for x,v in zip(rel,zr));checks['residual_identity']+=1
        rw=norm(sv(zw,b));rr=norm(sv(zr,b))
        checks['same_stage_exact_reconstruction_'+compare(rr,rw)]+=1
        aw=norm(sv(list(map(I,nw)),b));ar=norm(sv(list(map(I,nr)),b))
        checks['same_stage_native_reconstruction_'+('tie' if nw==nr else compare(ar,aw))]+=1
        if r2.l>0:
            ratios['weighted_transfer'].append(float((rw/r2.root()).mid()))
            ratios['reconstruction_transfer'].append(float((rr/r2.root()).mid()))
        stops[st]+=1;stops['iterations']+=it
        exact=flow(C,tv,t1,list(map(I,y)))
        p0=flow(C,tv,H,list(map(I,y)))
        chk,J=flow(C,t1,H,exact,True)
        assert all(x.overlap(v) for x,v in zip(chk,p0));checks['semigroup']+=1
        vals=[exact,a,b,z,YI]
        future=[p0]+[flow(C,t1,H,v) for v in vals[1:]]
        wt=expneg(I(C[1]*(H-t1)))
        all_local=norm(sv(YI,exact));sums['total']=sums['total']+all_local;atten['total']=atten['total']+wt*all_local
        for i,k in enumerate(CH):
            d=sv(vals[i+1],vals[i]);e=sv(future[i+1],future[i])
            accu[k]=av(accu[k],e);lin[k]=av(lin[k],iv(J,d))
            l=norm(d);sums[k]=sums[k]+l;atten[k]=atten[k]+wt*l;local_sq[k]=local_sq[k]+n2(d)
            # Exact-flow global contraction, compare outward intervals.
            assert norm(e).l<=(wt*l).u;checks['local_contraction']+=1
            maxwidth=max(maxwidth,*(x.width() for x in vals[i+1]+future[i+1]+e))
        y=y1
        direct=norm(sv(YI,flow(C,Q(0),t1,Y0)))
        if direct.mid()>peak[0].mid():peak=[direct,I(j+1)]
    end=sv(list(map(I,y)),true)
    zz=[isum(accu[k][i] for k in CH) for i in range(2)]
    assert all(x.overlap(v) for x,v in zip(end,zz));checks['global_telescope']+=1
    assert norm(end).l<=atten['total'].u;checks['global_contraction']+=1
    glin=[isum(lin[k][i] for k in CH) for i in range(2)]
    if not eta:
        for k in CH:
            assert all(x.overlap(v) for x,v in zip(lin[k],accu[k]))
            checks['linearized_exact']+=1
    rec=dict(method=M['name'],N=M['N'],p=M['p'],base=C[0],eta=int(eta),steps=nstep,q=q,policy=policy,
             checks=dict(checks),stops=dict(stops),max_width=float(maxwidth),max_beta=float(maxbeta),max_rho=float(maxrho),
             total=magnitude(end),peak=float(peak[0].mid()),tableau_channel_enclosure_radius=max(float(v.rad()) for v in zz),
             signed_total=[float(v.mid()) for v in end],linearized_total=magnitude(glin),
             linearized_total_discrepancy=magnitude(sv(glin,end)),transfer={k:stats(v) for k,v in ratios.items()},
             local_total_sum=float(sums['total'].mid()),atten_total_sum=float(atten['total'].mid()))
    rec['channels']={k:dict(signed=[float(v.mid()) for v in accu[k]],global_norm=magnitude(accu[k]),
                             global_radius=max(float(v.rad()) for v in accu[k]),
                             local_sum=float(sums[k].mid()),atten_sum=float(atten[k].mid()),
                             local_rms=f2(local_sq[k].mid()/nstep),linearized_norm=magnitude(lin[k]),
                             linearized_discrepancy=magnitude(sv(lin[k],accu[k]))) for k in CH}
    rec['total_box']=box(norm(end));rec['end_native']=[str(v) for v in y]
    for k in CH:rec['channels'][k]['global_box']=box(norm(accu[k]))
    arith=av(accu['stage'],accu['output']);rec['arithmetic_global']=magnitude(arith);rec['arithmetic_global_box']=box(norm(arith))
    rec['arithmetic_local_sum']=float((sums['stage']+sums['output']).mid());rec['arithmetic_atten_sum']=float((atten['stage']+atten['output']).mid())
    return rec

def stats(v):
    if not v:return dict(n=0)
    v=sorted(v);n=len(v)
    med=(v[(n-1)//2]+v[n//2])/2
    return dict(n=n,min=v[0],median=med,max=v[-1])

def cm_box(a,b,same=False):
    if same:return 'tie'
    a,b=[tuple(int(x,16) for x in v) for v in (a,b)]
    if a[1]<b[0]:return 'smaller'
    if b[1]<a[0]:return 'larger'
    if a[0]==a[1]==b[0]==b[1]:return 'tie'
    return 'unresolved'
def qstats(a):
    a=sorted(x for x in a if math.isfinite(x));n=len(a)
    return dict(n=n,p10=a[(n-1)//10],median=(a[(n-1)//2]+a[n//2])/2,p90=a[(9*(n-1))//10],max=a[-1]) if n else dict(n=0)
def safelyratio(a,b):
    return a/b if b>0 else float('inf')
def agg(rs,failures,plans):
    checks=Counter();stops=Counter()
    for r in rs:checks.update(r['checks']);stops.update(r['stops'])
    by={};paired=defaultdict(dict)
    for r in rs:paired[tuple(r[k] for k in ('method','base','eta','steps','q'))][r['policy']]=r
    for key,vals in paired.items():
        if len(vals)!=2:continue
        a,b=vals['weighted'],vals['reconstruction']
        for k in ('all',a['method'],str(a['q']),a['base'],'eta'+str(a['eta']),a['method']+'-'+str(a['q']),a['method']+'-'+a['base']):
            if k not in by:by[k]={'total':Counter(),'arith':Counter(),'total_ratio':[],'arith_ratio':[]}
            by[k]['total'][cm_box(b['total_box'],a['total_box'],a['end_native']==b['end_native'])]+=1
            by[k]['arith'][cm_box(b['arithmetic_global_box'],a['arithmetic_global_box'])]+=1
            by[k]['total_ratio'].append(safelyratio(b['total'],a['total']))
            by[k]['arith_ratio'].append(safelyratio(b['arithmetic_global'],a['arithmetic_global']))
    by={k:dict(total=dict(v['total']),arith=dict(v['arith']),total_ratio=qstats(v['total_ratio']),arith_ratio=qstats(v['arith_ratio'])) for k,v in by.items()}
    geom={}
    for lab,subset in [('all',rs),('linear',[r for r in rs if not r['eta']]),('nonlinear',[r for r in rs if r['eta']])]+[(k,[r for r in rs if r['base']==k]) for k,*_ in BASES]:
        G={}
        for ch in CH+('total','arithmetic'):
            def get(r,k):
                if ch=='total':
                    return dict(global_norm=r['total'],local_sum=r['local_total_sum'],atten_sum=r['atten_total_sum'],
                                linearized_discrepancy=r['linearized_total_discrepancy'],linearized_norm=r['linearized_total'])[k]
                if ch=='arithmetic':
                    return dict(global_norm=r['arithmetic_global'],local_sum=r['arithmetic_local_sum'],atten_sum=r['arithmetic_atten_sum'])[k]
                return r['channels'][ch][k]
            C=dict(global_over_unsigned=qstats([safelyratio(get(r,'global_norm'),get(r,'local_sum')) for r in subset]),
                   global_over_attenuated=qstats([safelyratio(get(r,'global_norm'),get(r,'atten_sum')) for r in subset]),
                   global_norm=qstats([get(r,'global_norm') for r in subset]))
            if ch!='arithmetic':C['linearized_relative_discrepancy']=qstats([safelyratio(get(r,'linearized_discrepancy'),get(r,'global_norm')) for r in subset])
            G[ch]=C
        G['total_over_sum_global_channels']=qstats([safelyratio(r['total'],sum(r['channels'][c]['global_norm'] for c in CH)) for r in subset])
        geom[lab]=G
    # Method-pair comparisons, matching order block, exact case, format, step count and policy.
    groups=defaultdict(list)
    for r in rs:groups[tuple(r[k] for k in ('N','base','eta','steps','q','policy'))].append(r)
    concord=defaultdict(Counter)
    from itertools import combinations
    for key,ls in groups.items():
        for a,b in combinations(ls,2):
            for c in CH+('total','arithmetic'):
                def values(r):
                    if c=='total':return r['total_box'],r['local_total_sum'],r['atten_total_sum'],r['linearized_total']
                    if c=='arithmetic':return r['arithmetic_global_box'],r['arithmetic_local_sum'],r['arithmetic_atten_sum'],None
                    v=r['channels'][c];return v['global_box'],v['local_sum'],v['atten_sum'],v['linearized_norm']
                x,y=values(a),values(b);truth=cm_box(x[0],y[0])
                if truth not in ('smaller','larger'):continue
                for name,ix in [('unsigned',1),('attenuated',2),('linearized',3)]:
                    if x[ix] is None:continue
                    val='smaller' if x[ix]<y[ix] else 'larger' if x[ix]>y[ix] else 'tie'
                    for stratum in ('all','eta'+str(a['eta']),a['base'],'q'+str(a['q'])):
                        concord[(c,stratum,name)][('concordant' if val==truth else 'tie' if val=='tie' else 'discordant')]+=1
    concord={'/'.join(k):dict(v) for k,v in concord.items()}
    conv=defaultdict(dict)
    for r in rs:
        if r['q']==113 and r['policy']=='reconstruction':
            conv[(r['method'],r['base'],r['eta'])][r['steps']]=r
    conv=[dict(method=k[0],base=k[1],eta=k[2],global_trunc_coarse=v[4]['channels']['truncation']['global_norm'],
               global_trunc_fine=v[16]['channels']['truncation']['global_norm'],
               effective_order=math.log(v[4]['channels']['truncation']['global_norm']/v[16]['channels']['truncation']['global_norm'],4))
          for k,v in conv.items() if 4 in v and 16 in v and v[16]['channels']['truncation']['global_norm']>0 and v[4]['channels']['truncation']['global_norm']>0]
    return dict(plans=plans,records=len(rs),failures=failures,steps=sum(r['steps'] for r in rs),checks=dict(checks),stops=dict(stops),
                max_width=max((r['max_width'] for r in rs),default=0),max_beta=max((r['max_beta'] for r in rs),default=0),
                max_rho=max((r['max_rho'] for r in rs),default=0),max_channel_radius=max((r['tableau_channel_enclosure_radius'] for r in rs),default=0),
                policy_comparison=by,transport=geom,concordance=concord,convergence=conv)

def main():
    mode=sys.argv[1] if len(sys.argv)>1 else 'pilot'
    rest=[x for x in sys.argv[2:] if not x.startswith('--')]
    shard=int(rest[0]) if rest else None
    Nlist=(2,6) if mode=='pilot' else (2,4,6)
    methods=[tableaux(N,k) for N in Nlist for k in ('gauss','lobatto','radau')]
    fms=(11,24,53,113) if mode!='tiny' else (11,53)
    records=[];fails=[];tot=0;plans=[]
    for i,M in enumerate(methods):
        for q in fms:
            try:Mq=store_method(M,q)
            except ArithmeticError as e:
                fails.append(dict(method=M['name'],q=q,phase='rounding',message=str(e)));continue
            bs=BASES[:3] if mode=='pilot' else BASES
            if mode=='tiny':bs=BASES[:1]
            for base,eta in product(bs,(0,4)):
                for nn in ((4,) if mode=='tiny' else (4,16)):
                    for policy in ('weighted','reconstruction'):
                        # Full-prespecified balanced factorial; shards by method.
                        if shard is not None and i!=shard:continue
                        plans.append((M,Mq,base+(eta,),nn,q,policy))
    for M,Mq,C,nn,q,policy in plans:
        tot+=1
        try:
            r=run_trajectory(M,Mq,C,nn,q,policy);records.append(r)
        except (ArithmeticError,ValueError,OverflowError) as e:
            fails.append(dict(method=M['name'],base=C[0],eta=C[4],steps=nn,q=q,policy=policy,phase='trajectory',message=str(e)))
        if tot%10==0:print('PROGRESS',tot,len(plans),len(records),len(fails),file=sys.stderr,flush=True)
    d=dict(schema=1,mode=mode,shard=shard,plans=len(plans),records=records,failures=fails)
    raw=json.dumps(d,sort_keys=True,separators=(',',':'),allow_nan=False)
    summary=agg(records,fails,len(plans));summary['detail_sha256']=hashlib.sha256((raw+'\n').encode()).hexdigest();summary['schema']=1;summary['mode']=mode;summary['shard']=shard
    print(raw if '--raw' in sys.argv else json.dumps(summary,sort_keys=True,separators=(',',':'),allow_nan=False))
if __name__=='__main__':main()
