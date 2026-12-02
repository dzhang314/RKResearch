#!/usr/bin/env python3
"""Degree-103 resultant and anchored forward gate, standard-library replay."""
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod

D = (1,-27,225,-825,1485,-1287,429)
G = (0,*D)
ROOTS = {202751:(8122,39185,86172,116580,163567,194630),
         202987:(9318,19286,22445,180543,183702,193670)}


class Fp:
    def __init__(self,p): self.p=p
    def trim(self,f):
        f=list(f)
        while f and not f[-1]: f.pop()
        return f
    def co(self,f,i): return f[i] if i<len(f) else 0
    def add(self,f,g):
        return self.trim((self.co(f,i)+self.co(g,i))%self.p
                         for i in range(max(len(f),len(g))))
    def sub(self,f,g):
        return self.trim((self.co(f,i)-self.co(g,i))%self.p
                         for i in range(max(len(f),len(g))))
    def sc(self,f,a): return self.trim((v*a)%self.p for v in f)
    def inv(self,a): return pow(a%self.p,-1,self.p)
    def mul(self,f,g):
        if not f or not g:return []
        n=len(f)+len(g)-1
        p=self.p
        if min(len(f),len(g))<=7:
            out=[0]*n
            for i,a in enumerate(f):
                if a:
                    for j,b in enumerate(g):out[i+j]+=a*b
            return self.trim(v%p for v in out)
        bits=64
        assert min(len(f),len(g))*(p-1)**2 < 1<<bits
        ax=sum(a<<(bits*i) for i,a in enumerate(f))
        ay=sum(a<<(bits*i) for i,a in enumerate(g))
        z=(ax*ay).to_bytes(8*n,'little')
        return self.trim(int.from_bytes(z[i:i+8],'little')%p for i in range(0,8*n,8))
    def div(self,f,g):
        f=self.trim(f); g=self.trim(g)
        p=self.p; d=len(g)-1; inv=self.inv(g[-1])
        q=[0]*max(0,len(f)-d)
        while len(f)>d:
            i=len(f)-1-d; v=f[-1]*inv%p; q[i]=v
            for j in range(d): f[i+j]=(f[i+j]-v*g[j])%p
            f.pop()
            while f and not f[-1]: f.pop()
        return self.trim(q),f
    def rem(self,f,g): return self.div(f,g)[1]
    def exact(self,f,g):
        a,b=self.div(f,g)
        assert not b
        return a
    def gcd(self,f,g):
        while g:f,g=g,self.rem(f,g)
        return self.sc(f,self.inv(f[-1])) if f else []
    def deriv(self,f): return self.trim(i*f[i]%self.p for i in range(1,len(f)))
    def at(self,f,x):
        y=0; p=self.p
        for a in reversed(f):y=(y*x+a)%p
        return y
    def J(self,f,x): return sum(self.inv(i+1)*a*pow(x,i+1,self.p)
                               for i,a in enumerate(f))%self.p
    def sum(self,fs):
        r=[]
        for f in fs:r=self.add(r,f)
        return r
    def product(self,fs):
        r=[1]
        for f in fs:r=self.mul(r,f)
        return r
    def hull(self,X):return self.product([(-x)%self.p,1] for x in X)
    def cardinal(self,X):
        return {r:self.sc(self.hull(t for t in X if t!=r),
                          self.inv(prod(r-t for t in X if t!=r))) for r in X}
    def det(self,M):
        M=[list(row) for row in M]
        d=1; p=self.p
        for j in range(len(M)):
            i=next((i for i in range(j,len(M)) if M[i][j]%p),None)
            if i is None:return 0
            if i!=j:M[i],M[j]=M[j],M[i];d=-d
            v=M[j][j]%p;d=d*v%p;w=self.inv(v)
            for i in range(j+1,len(M)):
                a=M[i][j]*w%p
                if a:
                    for k in range(j+1,len(M)):M[i][k]=(M[i][k]-a*M[j][k])%p
        return d%p
    def interp_consecutive(self,vals):
        diff=list(vals); a=[]; basis=[1]; p=self.p
        for i in range(len(vals)):
            a=self.add(a,self.sc(basis,diff[0]))
            diff=[(v-u)%p for u,v in zip(diff,diff[1:])]
            basis=self.sc(self.mul([(-i)%p,1],basis),self.inv(i+1))
        return a
    def leg(self,n):
        return [(-1)**(n-j)*comb(n,j)*comb(n+j,j)%self.p for j in range(n+1)]


class Split(Exception):
    def __init__(self,a,b):self.a=a;self.b=b


class Etale:
    """F_p[s]/r with dynamic splitting when an actual pivot is a zero divisor."""
    def __init__(self,B,r):
        assert len(r)>1 and r[-1]==1
        self.B=B; self.r=r; self.d=len(r)-1
        inv_rev=[1]
        for j in range(1,self.d):
            inv_rev.append(-sum(r[-1-i]*inv_rev[j-i] for i in range(1,j+1))%B.p)
        self.inv_rev=inv_rev
    def rem(self,f):
        B=self.B; d=self.d; k=len(f)-d
        if k<=0:return B.trim(f)
        if k>d:return B.rem(f,self.r)
        x=B.mul(f[-k:][::-1],self.inv_rev[:k])
        q=[B.co(x,i) for i in range(k)][::-1]
        u=B.mul(q,self.r)
        r=B.trim((B.co(f,i)-B.co(u,i))%B.p for i in range(d))
        return r
    def c(self,a):return [a%self.B.p] if a%self.B.p else []
    def add(self,x,y):return self.B.add(x,y)
    def sub(self,x,y):return self.B.sub(x,y)
    def sc(self,x,a):return self.B.sc(x,a)
    def mul(self,x,y):return self.rem(self.B.mul(x,y))
    def inv(self,x):
        assert x
        B=self.B
        r0,r1=self.r,x;v0,v1=[],[1]
        while r1:
            q,r2=B.div(r0,r1)
            r0,r1=r1,r2
            v0,v1=v1,B.sub(v0,B.mul(q,v1))
        if len(r0)>1:
            g=B.sc(r0,B.inv(r0[-1]))
            g1=B.exact(self.r,g)
            assert len(g1)>1
            raise Split(g,g1)
        return self.rem(B.sc(v0,B.inv(r0[0])))
    def unit(self,f):return len(self.B.gcd(f,self.r))==1


class PA:
    """Polynomials over Etale; lists in ascending powers."""
    def __init__(self,E):self.E=E
    def co(self,f,i):return f[i] if i<len(f) else []
    def trim(self,f):
        f=list(f)
        while f and not f[-1]:f.pop()
        return f
    def c(self,a):
        a=self.E.c(a)
        return [a] if a else []
    def add(self,f,g):return self.trim(self.E.add(self.co(f,i),self.co(g,i))
                         for i in range(max(len(f),len(g))))
    def sub(self,f,g):return self.trim(self.E.sub(self.co(f,i),self.co(g,i))
                         for i in range(max(len(f),len(g))))
    def sc(self,f,a):return self.trim(self.E.sc(v,a) for v in f)
    def mul(self,f,g):
        if not f or not g:return []
        r=[[] for _ in range(len(f)+len(g)-1)]
        E=self.E
        for i,a in enumerate(f):
            if a:
                for j,b in enumerate(g):
                    if b:r[i+j]=E.add(r[i+j],E.mul(a,b))
        return self.trim(r)
    def div(self,f,g):
        f=self.trim(f);g=self.trim(g);E=self.E;d=len(g)-1
        inv=E.inv(g[-1]);q=[[] for _ in range(max(0,len(f)-d))]
        while len(f)>d:
            i=len(f)-1-d;v=E.mul(f[-1],inv);q[i]=v
            for j in range(d): f[i+j]=E.sub(f[i+j],E.mul(v,g[j]))
            f.pop()
            while f and not f[-1]: f.pop()
        return self.trim(q),f
    def rem(self,f,g):return self.div(f,g)[1]
    def exact(self,f,g):
        a,b=self.div(f,g);assert not b
        return a
    def at(self,f,x):
        a=[]
        for v in reversed(f):a=self.E.add(self.E.mul(a,x),v)
        return a
    def sum(self,fs):
        r=[]
        for f in fs:r=self.add(r,f)
        return r
    def J(self,f):return [[]]+[self.E.sc(v,self.E.B.inv(i+1)) for i,v in enumerate(f)]
    def det(self,M):
        E=self.E; n=len(M); s=[]
        for rows in permutations(range(n)):
            inv=sum(rows[i]>rows[j] for i in range(n) for j in range(i+1,n))
            u=[1]
            for i,j in enumerate(rows):u=E.mul(u,M[i][j])
            s=E.add(s,E.sc(u,(-1)**inv))
        return s


def setup(p):
    B=Fp(p)
    assert all(p%i for i in range(2,isqrt(p)+1))
    R=tuple(x for x in range(p) if not B.at(D,x))
    assert R==ROOTS[p] and set(R)=={(1-r)%p for r in R}
    assert B.sc(B.hull(R),429)==[v%p for v in D]
    assert 0 not in R and 1 not in R and 429%p
    assert all(r-2*s and (r-2*s)%p for r,s in permutations(R,2))
    beta={r:B.J(f,1) for r,f in B.cardinal((*R,0,1)).items()}
    G1=B.deriv(G)
    g={r:beta[(1-r)%p]*B.at(G1,1-r)%p for r in R}
    assert all(g[r]==B.inv(56*r*B.at(B.leg(7),r)) for r in R)
    return B,R,g


def tables(B,R,g,z):
    p=B.p; X=tuple(r for r in R if r!=z); p5=[0]+B.hull(X)
    I={r:B.J(p5,r) for r in R}; assert all(I.values())
    C5=B.cardinal(X);C6=B.cardinal(R)
    rho={r:[0]+[B.co(C5[r],j-1)*B.inv(r*C5[r][4])%p for j in range(1,6)]
         for r in X}
    rho[z]=[-sum(rho[r][j]*I[r]*C6[r][5] for r in X)*B.inv(I[z]*C6[z][5])%p
            for j in range(6)]
    Q=[[sum(rho[r][j]*B.co(C6[r],i)*B.inv(g[r]) for r in R)%p
        for j in range(6)] for i in range(6)]
    return X,p5,rho,Q


def moment_polys(B,p5):
    ms=[B.sc(B.product([1,-k%B.p] for k in range(j+1,6)),factorial(j))
        for j in range(1,6)]
    fs=[B.sc(B.product([1,-k%B.p] for k in range(j+1,7)),
               B.co(p5,j)*factorial(j)*B.inv(720)) for j in range(1,7)]
    assert fs[-1]==[1]
    return ms,fs


def eval_prep(B,z,R,g):
    X,p5,rho,Q=tables(B,R,g,z);ms,fs=moment_polys(B,p5)
    # For the scalar determinant samples F stays monic even where H drops degree.
    vals=[]
    for S in range(105):
        f=[B.at(v,S) for v in fs]
        m=[B.at(v,S) for v in ms]
        q=[[v[j+1]*m[j]%B.p for j in range(5)] for v in Q]
        r={a:[rho[a][j+1]*m[j]%B.p for j in range(5)] for a in X}
        vals.append((f,q,r))
    return X,p5,rho,Q,ms,fs,vals


def form_nd(B,rho,a,b):
    u=B.sc(rho[a],a**3*(a-2*b))
    v=B.sc(rho[b],b**3*(2*a-b))
    return B.add(B.sc(u,b),B.sc(v,a)),B.add(u,v)


def homogeneous(B,f,Q,n,d):
    one=B.c(1) if isinstance(B,PA) else [1]
    ds=[one];ns=[one]
    for _ in range(5):
        ds.append(B.rem(B.mul(ds[-1],d),f))
        ns.append(B.rem(B.mul(ns[-1],n),f))
    return B.rem(B.sum(B.mul(Q[i],B.mul(ns[i],ds[5-i])) for i in range(6)),f)


def scalar_norm(B,h,f):
    d=len(f)-1
    a=[B.rem([0]*j+h,f) for j in range(d)]
    return B.det([[B.co(v,i) for v in a] for i in range(d)])


def evaluate_component(B,r,F,H,Q,n,d,z,ends):
    E=Etale(B,r); A=PA(E)
    try:
        f=A.trim(E.rem(v) for v in F)
        h=A.trim(E.rem(v) for v in H)
        # Euclidean gcd in A, with dynamic splitting on a nonunit leading term.
        while h:f,h=h,A.rem(f,h)
        assert len(f)==2, ("nonlinear fibre gcd",B.p,z,len(r)-1,len(f)-1)
        av=E.mul(E.sc(f[0],-1),E.inv(f[1]))
        assert not A.at([E.rem(v) for v in F],av) and not A.at([E.rem(v) for v in H],av)
        nv=A.at([E.rem(v) for v in n],av)
        dv=A.at([E.rem(v) for v in d],av)
        lam=E.mul(nv,E.inv(dv));tau=E.sub([1],lam)
        q=[A.at([E.rem(v) for v in f],av) for f in Q]
        Qx=[E.B.sum(E.sc(q[k],(-1)**i*comb(k,i)) for k in range(i,6))
               for i in range(6)]
        P=A.exact(Qx,[E.sc(tau,-1),[1]])
        assert len(P)==5 and E.unit(P[-1]),("P quartic pivot",B.p,z)
        # The actual real pole guards need not survive reduction.
        # The certified commutator and clean primitive below divide by neither.
        alpha=1-z
        H8=[E.c(x) for x in B.add(B.leg(6),B.leg(7))]
        hh=A.at(H8,E.c(alpha)); assert E.unit(hh)
        W=A.mul([[],[1]],A.mul([E.c(-alpha),[1]],P))
        I0=A.J(W); I1=A.J([[]]+W)
        K0=A.sub([E.mul(hh,v) for v in I0],
                 [E.mul(A.at(I0,E.c(alpha)),v) for v in H8])
        K1=A.sub([E.mul(hh,v) for v in I1],
                 [E.mul(A.at(I1,E.c(alpha)),v) for v in H8])
        H9=[E.c(x) for x in B.add(B.leg(5),B.leg(6))]
        hh9=A.at(H9,E.c(alpha))
        anchored=A.sub([E.mul(hh,v) for v in H9],[E.mul(hh9,v) for v in H8])
        Ge=[E.c(v) for v in G]
        rems=[A.rem(v,P) for v in (anchored,Ge,[[]]+Ge,[[],[]]+Ge)]
        det=A.det([[A.co(f,i) for f in rems] for i in range(4)])
        assert E.unit(det),("actual grade-nine commutator fails",B.p,z,r,det)
        Y=A.sub(K1,[E.mul(tau,v) for v in K0])
        for s in ends:
            assert E.unit(A.at(Y,E.c(1-s))),("anchored next-clean primitive",B.p,z,s,r)

        return len(r)-1,1
    except Split as hit:
        a,n0=evaluate_component(B,hit.a,F,H,Q,n,d,z,ends)
        b,n1=evaluate_component(B,hit.b,F,H,Q,n,d,z,ends)
        return a+b,n0+n1


def work(p):
    B,R,g=setup(p)
    counts=[0,0,0]
    products=[1]
    deflate=B.product([(-B.inv(j))%p,1] for j in range(2,6)
                           for _ in range(6*(j-1)))
    for z in R:
        X,p5,rho,Q,ms,fs,vals=eval_prep(B,z,R,g)
        for a,b in combinations(X,2):
            vals0=[]
            for f,q,r in vals:
                n,d=form_nd(B,r,a,b)
                vals0.append(scalar_norm(B,homogeneous(B,f,q,n,d),f))
            R103=B.interp_consecutive(vals0[:104])
            assert len(R103)==104 and B.at(R103,104)==vals0[104]
            R43=B.exact(R103,deflate)
            assert len(R43)==44
            products[0]=products[0]*R43[-1]%p
            R43=B.sc(R43,B.inv(R43[-1]))
            square=B.gcd(R43,B.deriv(R43))
            assert square==[1], ("squarefree guard",p,z,a,b,square)
            E=Etale(B,R43); A=PA(E)
            Fa=[E.rem(f) for f in fs]
            Qa=[[E.sc(E.rem(ms[j]),v[j+1]) for j in range(5)] for v in Q]
            ra={r:[E.sc(E.rem(ms[j]),rho[r][j+1]) for j in range(5)] for r in (a,b)}
            na,da=form_nd(A,ra,a,b)
            H=homogeneous(A,Fa,Qa,na,da)
            rr,ncomponents=evaluate_component(B,R43,Fa,H,Qa,na,da,z,[s for s in X if s not in (a,b)])
            assert rr==43
            counts[0]+=1; counts[1]+=rr; counts[2]+=ncomponents
        print(p,z,"end",*counts,flush=True)
    assert counts==[60,2580,60] and products[0]=={202751:54751,202987:129625}[p]
    print(p,"ordered-anchor-independent pairs / residue roots / dynamic leaves",
          counts,"degree-43 leading product",products[0],flush=True)


if __name__=="__main__":
    for prime in ROOTS:
        work(prime)
