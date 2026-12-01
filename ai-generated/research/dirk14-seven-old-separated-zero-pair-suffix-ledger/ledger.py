"""Exact chronological criterion, given a guarded scalar h cofactor.

Raw indexing: two zero helpers, early pair member, nine ordinary,
terminal pair member. Routine weights in columns are divided by the
ordinary OUTPUT weight of that column, never by a zero helper weight.
"""
from functools import reduce
from operator import mul


class Exact:
    def __init__(self, zero, one):
        self.z=zero
        self.o=one

    def pw(self,x,j):
        return x**j if j else self.o

    def dot(self,a,b):
        return sum((x*y for x,y in zip(a,b)),self.z)

    def prod(self,v):
        return reduce(mul,v,self.o)

    def val(self,a,x):
        return reduce(lambda b,c:b*x+c,reversed(a),self.z)

    def poly(self,roots):
        p=[self.o]
        for x in roots:
            p=[-x*(p[j]if j<len(p)else self.z)+(p[j-1]if j else self.z)
               for j in range(len(p)+1)]
        return p

    def cards(self,xs):
        assert len(set(xs))==len(xs)
        ps=[self.poly(xs[:i]+xs[i+1:])for i in range(len(xs))]
        return [[v/self.val(p,x)for v in p]for p,x in zip(ps,xs)]

    def interpolate(self,xs,vs):
        return [self.dot(vs,p)for p in zip(*self.cards(xs))]

    def power_solve(self,xs,m):
        """Solve the first len(xs) power rows, exactly, by Lagrange."""
        ans=[self.dot(p,m)for p in self.cards(xs)]
        assert all(self.dot(ans,[self.pw(a,j)for a in xs])==m[j]
                   for j in range(len(xs)))
        return ans

    def null(self,xs,k):
        """Basis of the annihilator of the first k power rows."""
        assert k<=len(xs)
        P=[1/self.prod(x-y for j,y in enumerate(xs)if i!=j)
           for i,x in enumerate(xs)]
        return [[p*self.pw(x,j)for p,x in zip(P,xs)]
                for j in range(len(xs)-k)]

    def affine(self,A,b):
        """Small exact RREF. Return coefficient rank, chosen point, residual row indices."""
        n=len(A[0]);m=len(A)
        T=[list(a)+[v]for a,v in zip(A,b)]
        p=[]
        r=0
        for j in range(n):
            ix=next((i for i in range(r,m)if T[i][j]),None)
            if ix is None:continue
            T[r],T[ix]=T[ix],T[r]
            u=T[r][j]
            T[r]=[v/u for v in T[r]]
            for i in range(m):
                if i!=r:
                    u=T[i][j]
                    T[i]=[a-u*b for a,b in zip(T[i],T[r])]
            r+=1;p.append(j)
        ans=[self.z]*n
        for i,j in enumerate(p):ans[j]=T[i][-1]
        errs=[i for i,row in enumerate(A)if self.dot(row,ans)!=b[i]]
        return r,ans,errs

    def square(self,A,b):
        r,p,errs=self.affine(A,b)
        assert not errs and r==len(A)==len(A[0])
        return p


def plus(v,ds,t):
    return [a+sum(b*c for b,c in zip(d,t))for a,d in zip(v,zip(*ds))]


def close_column(K,X,H,m,g,k):
    """The exact extra conditions in an earlier suffix after five forced columns.

    X,H are on the still-reachable ORDINARY rows only.
    m is a length-seven power target; g,k are H and XH targets.
    Returns ordinary solution (or None), rank of the retained two
    actions on the power-null space, failed residual names.
    """
    n=len(X)
    assert n in (6,7,8,9) and len(m)==7 and len(H)==n
    HX=[a*b for a,b in zip(H,X)]
    D=K.dot
    if n<=7:
        mu=K.power_solve(X,m)
        errors=[]
        if n==6 and D(mu,[x**6 for x in X])!=m[6]:errors.append("D6")
        if D(mu,H)!=g:errors.append("g")
        if D(mu,HX)!=k:errors.append("k")
        return (None if errors else mu),0,errors
    # The unassigned earliest one or two entries are initially zero.
    mu=[K.z]*(n-7)+K.power_solve(X[-7:],m)
    L=K.null(X,7)
    A=[[D(row,p)for p in L]for row in (H,HX)]
    if n==9:
        a,b,c=[D(L[0],[h*K.pw(x,j)for h,x in zip(H,X)])for j in range(3)]
        assert A==[[a,b],[b,c]]
    rank,t,err=K.affine(A,[g-D(H,mu),k-D(HX,mu)])
    if err:return None,rank,["g" if i==0 else "k" for i in err]
    mu=plus(mu,L,t)
    assert all(D(mu,[K.pw(x,j)for x in X])==m[j]for j in range(7))
    assert D(mu,H)==g and D(mu,HX)==k
    return mu,rank,[]


def sig(K,c):
    """Three real primitive restores, in actual forward clocks."""
    b=c*(c-K.o)
    return [b*(c**j-6*K.o/((j+2)*(j+3)))for j in range(1,4)]


def jsig(K,c):
    # integral of (t²-t)*(t^j - 6/((j+2)(j+3))) from 0 to c.
    return [c**(j+3)/(j+3)-c**(j+2)/(j+2)-
            6*K.o*(c**3/3-c*c/2)/((j+2)*(j+3))for j in range(1,4)]


def restore(K,raw,clocks):
    """Only input raw entries on columns >=3 are used."""
    n=len(clocks)
    S=[sig(K,c)for c in clocks]
    Q=[list(r)for r in zip(*S[:3])]
    assert K.affine(Q,[K.z]*3)[0]==3
    N=[list(r)for r in raw]
    assert N[:2]==[[K.z],[K.z,K.z]] and all(len(r)==i+1 for i,r in enumerate(N))
    for i in range(2,n):
        J=jsig(K,clocks[i])
        rhs=[u-K.dot(N[i][3:],[w[j]for w in S[3:i+1]])for j,u in enumerate(J)]
        N[i][:3]=K.square(Q,rhs)
        assert [K.dot(N[i],[v[j]for v in S])for j in range(3)]==J
    return N


def adj(K,N,w):
    return [sum((w[i]*N[i][j]for i in range(j,len(N))),K.z)
            for j in range(len(N))]


def defect(K,N,w,X,j):
    return [a-w*x**(j+1)/(j+1)
            for a,w,x in zip(adj(K,N,[w*K.pw(x,j)for w,x in zip(w,X)]),w,X)]


class Geometry:
    """Signed actual scalar endpoints, nine ordinary sites, opposite co-site pair."""
    def __init__(self,K,X,x,rho):
        self.K=K
        assert len(X)==9 and len(set([K.z,K.o,*X,x]))==12 and rho
        self.X=list(X)
        self.x=x
        self.rho=rho
        c=[K.z,K.o]+[K.o-t for t in X]
        w=[sum((a/(j+1)for j,a in enumerate(p)),K.z)for p in K.cards(c)]
        assert all(w)
        assert all(K.dot(w,[K.pw(t,j)for t in c])==K.o/(j+1)for j in range(14))
        self.w=w[2:]
        self.wold=w[:2]
        self.xr=[4*K.o/5,3*K.o/5,x,*X,x]
        self.wr=[K.z,K.z,rho,*self.w,-rho]
        self.c=[K.o-t for t in self.xr]
        self.U=[2*t-K.o for t in X]
        self.u=2*x-K.o
        L=self.U+[self.u]
        self.den={u:(u*u-K.o)*K.prod(u-v for v in L if v!=u)for u in L}
        assert all(self.den.values())
        self.d=[K.z]*13
        self.d[2]=rho*x*x/2;self.d[-1]=-self.d[2]
        self.hf=self.d[-1]*x

    def lift(self,P,f):
        h=[self.K.val(P,u)/self.den[u]for u in self.U]
        e=self.K.val(P,self.u)/self.den[self.u]-f
        return [self.K.z,self.K.z,e,*h,f]


def fitline(ya,za,y,z):
    slope=(za-ya)/(z-y)
    return lambda t:ya+slope*(t-y)


def plan(G,R):
    """Check all ordinary columns, as a function of guarded scalar data.

    R is the normalized actual pooled h quadratic. An exception describes
    an earlier failed true contact; otherwise all m=6..9 are tested
    independently. On success build N with the uniquely restored prefix.
    """
    K=G.K;Z,O=K.z,K.o
    X,x,w=G.X,G.x,G.w
    y,z=X[-1],X[-2]
    d=G.d
    Hraw=G.lift(R,G.hf)
    H=[h/v for h,v in zip(Hraw[3:12],w)]
    Hf=x**3/2
    assert H[-1] and H[-2] and len(R)<=3
    lam=2*(3*x-y)*(x-y)/(3*x*x)
    term=[2*h/(x*x)for h in H]
    C={}
    def Q(j,k):
        return K.dot(C[j],[K.pw(t,k)for t in X[j:]])+K.pw(x,k)*term[j]-X[j]**(k+1)/(k+1)
    def g(j,useX=False):
        A=[h*t if useX else h for h,t in zip(H[j:],X[j:])]
        return K.dot(C[j],A)+(x*Hf if useX else Hf)*term[j]
    def powmom(j,k,d3=None):
        add=lam*H[j] if k==2 else d3(X[j])*H[j] if k==3 else Z
        return X[j]**(k+1)/(k+1)+add-K.pw(x,k)*term[j]
    for j in (8,7):
        n=9-j
        C[j]=K.power_solve(X[j:],[powmom(j,k)for k in range(n)])
        if [Q(j,k)for k in range(3)]!=[Z,Z,lam*H[j]]:
            raise ValueError(("ordinary last contact",n))
    f3=fitline(Q(8,3)/H[8],Q(7,3)/H[7],y,z)
    fg=fitline(g(8)/H[8],g(7)/H[7],y,z)
    for j in (6,5):
        n=9-j
        C[j]=K.power_solve(X[j:],[powmom(j,k,f3)for k in range(n)])
        if Q(j,3)!=f3(X[j])*H[j] or g(j)!=fg(X[j])*H[j]:
            raise ValueError(("ordinary third/fourth contact",n))
    j=4
    mu0=[Z]+K.power_solve(X[-4:],[powmom(j,k,f3)for k in range(4)])
    L=K.null(X[j:],4)
    assert len(L)==1
    Δ=K.dot(H[j:],L[0])
    if not Δ:raise ValueError("last-five row [1,X,X²,X³,H] is singular")
    eta=(fg(X[j])*H[j]-Hf*term[j]-K.dot(H[j:],mu0))/Δ
    C[j]=plus(mu0,L,[eta])
    df=lambda f: G.lift(K.interpolate(G.U[-5:],[f(j)*w[j]*G.den[G.U[j]]
                                               for j in range(4,9)]),f(9))
    def W(k):
        return df(lambda j:Q(j,k)if j<9 else -G.rho*x**(k+1)*k/(k+1))
    hi={k:W(k)for k in (4,5,6)}
    kk=df(lambda j:g(j,True)if j<9 else x*x*G.hf)
    results={}
    for j in (3,2,1,0):
        n=9-j
        m=[powmom(j,k,f3)if k<=3 else
           X[j]**(k+1)/(k+1)+hi[k][j+3]/w[j]-x**k*term[j] for k in range(7)]
        target=fg(X[j])*H[j]-Hf*term[j]
        kt=kk[j+3]/w[j]-x*Hf*term[j]
        ans,rank,errors=close_column(K,X[j:],H[j:],m,target,kt)
        results[n]=(rank,errors)
        if ans is not None:C[j]=ans
    if any(a[1]for a in results.values()):return None,results
    N=[[Z]*(i+1)for i in range(13)]
    N[-1][-1]=x
    for j,p in C.items():
        for i,v in enumerate(p,j):N[i+3][j+3]=w[j]*v/w[i]
        N[-1][j+3]=-w[j]*term[j]/G.rho
    N=restore(K,N,G.c)

    def tied(f,last):
        coef=(last-f(x)*G.hf)/d[-1]
        return [f(t)*h+coef*v for t,h,v in zip(G.xr,Hraw,d)]
    target=[[Z]*13,d,tied(lambda t:lam, -2*G.rho*x**3/3),
            tied(f3, -3*G.rho*x**4/4),*[hi[j]for j in (4,5,6)]]
    assert [defect(K,N,G.wr,G.xr,j)for j in range(7)]==target
    assert adj(K,N,d)==Hraw
    assert adj(K,N,Hraw)==tied(fg,x*G.hf)
    assert adj(K,N,[t*h for t,h in zip(G.xr,Hraw)])==kk
    return N,results
