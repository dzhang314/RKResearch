#!/usr/bin/env python3
"""Exact later-pole placement exclusions at the two fixed split primes."""
from itertools import permutations
from math import comb, isqrt, prod

D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D
ROOTS = {202751:[8122,39185,86172,116580,163567,194630],
         202987:[9318,19286,22445,180543,183702,193670]}

EXPECTED={
    202751:[[8481,152097,48349,26934,169466,44512,129832],
            [182716,175841,101577,120986,120986],
            [867,176006,27536,99169]],
    202987:[[63714,107775,148691,119723,147135,1225,60235],
            [202054,42317,39616,140293,140293],
            [65024,166900,168514,119540]],
}

class Fp:
    def __init__(self,p):
        self.p=p
    def inv(self,x):
        return pow(x%self.p,-1,self.p)
    def trim(self,f):
        f=[a%self.p for a in f]
        while f and not f[-1]: f.pop()
        return f
    def coeff(self,f,i):
        return f[i] if i<len(f) else 0
    def sc(self,f,a):
        return self.trim([a*c for c in f])
    def add(self,f,g):
        return self.trim([self.coeff(f,i)+self.coeff(g,i) for i in range(max(len(f),len(g)))])
    def sub(self,f,g):
        return self.add(f,self.sc(g,-1))
    def mul(self,f,g):
        if not f or not g: return []
        r=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g): r[i+j]+=a*b
        return self.trim(r)
    def product(self,fs):
        r=[1]
        for f in fs:r=self.mul(r,f)
        return r
    def hull(self,rs):
        return self.product([-r,1] for r in rs)
    def ev(self,f,x):
        y=0
        for a in reversed(f):y=(x*y+a)%self.p
        return y
    def div(self,f,g):
        f,g=self.trim(f),self.trim(g)
        lead=self.inv(g[-1])
        q=[0]*max(0,len(f)-len(g)+1)
        while len(f)>=len(g):
            j=len(f)-len(g)
            q[j]=lead*f[-1]%self.p
            f=self.sub(f,[0]*j+self.sc(g,q[j]))
        return self.trim(q),f
    def rem(self,f,g):
        return self.div(f,g)[1]
    def exact(self,f,g):
        q,r=self.div(f,g)
        assert not r
        return q
    def gcd(self,f,g):
        f,g=self.trim(f),self.trim(g)
        while g:f,g=g,self.rem(f,g)
        return self.sc(f,self.inv(f[-1])) if f else []
    def multiplegcd(self,fs):
        ans=[]
        for f in fs:ans=self.gcd(ans,f)
        return ans
    def integral(self,f):
        return [0]+[a*self.inv(j+1)%self.p for j,a in enumerate(f)]
    def J(self,f,x):
        return self.ev(self.integral(f),x)
    def cardinal(self,X):
        return {r:self.sc(self.hull(t for t in X if t!=r),
                          self.inv(prod(r-t for t in X if t!=r))) for r in X}
    def interp(self,X,values):
        r=[]
        for a,v in zip(self.cardinal(X).values(),values):r=self.add(r,self.sc(a,v))
        return r
    def det(self,M):
        M=[list(row) for row in M]
        d=1
        for i in range(len(M)):
            k=next((k for k in range(i,len(M)) if M[k][i]%self.p),None)
            if k is None:return 0
            if k!=i:M[i],M[k]=M[k],M[i]; d=-d
            z=M[i][i]%self.p
            d=d*z%self.p
            w=self.inv(z)
            for j in range(i+1,len(M)):
                c=w*M[j][i]%self.p
                for h in range(i+1,len(M)):M[j][h]=(M[j][h]-c*M[i][h])%self.p
        return d
    def result(self,f,g):
        f,g=self.trim(f),self.trim(g)
        m,n=len(f)-1,len(g)-1
        return self.det([[0]*i+f+[0]*(n-1-i) for i in range(n)]
                        +[[0]*i+g+[0]*(m-1-i) for i in range(m)])
    def powersum(self,terms):
        a=[]
        for t in terms:a=self.add(a,t)
        return a
    def leg(self,n):
        return [(-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]

def setup(p):
    B=Fp(p)
    assert all(p%i for i in range(2,isqrt(p)+1)) and D[-1]%p
    assert all(B.inv(i) for i in range(1,15))
    rs=[x for x in range(p) if B.ev(D,x)==0]
    assert rs==ROOTS[p] and set(rs)=={(1-r)%p for r in rs}
    assert not (0 in rs or 1 in rs)
    assert B.trim(D)==B.sc(B.hull(rs),D[-1])
    assert all((a-2*b)%p for a,b in permutations(rs+[1],2))
    beta={x:B.J(f,1) for x,f in B.cardinal(rs+[0,1]).items()}
    gp=[i*v for i,v in enumerate(G)][1:]
    rho={r:B.ev(gp,1-r)*beta[(1-r)%p]%p for r in rs}
    assert all(rho.values())
    return B,rs,rho

class Tuple:
    def __init__(self,B,rs,rho,A):
        self.B,self.A,self.rs,self.rho=B,A,rs,rho
        p=B.p
        a,b=A[:2]
        self.A4=A[:4]
        self.z=next(r for r in rs if r not in A)
        self.alpha=(1-self.z)%p
        self.beta=(1-A[-1])%p
        self.e=A[-1]
        self.F4=B.hull(self.A4)
        self.F5=B.hull(A)
        self.I4={r:B.J([0]+self.F4,r) for r in self.A4}
        self.I5={r:B.J([0]+self.F5,r) for r in rs}
        assert all(self.I5[r] for r in A)
        V={r:[pow(1-r,j,p)*rho[r]%p for j in range(5)] for r in rs}
        first=[(a**3*(a-2*b)*u+b**3*(2*a-b)*v)%p for u,v in zip(V[a],V[b])]
        C5=B.cardinal(A)
        fit=[
            [self.I5[r]*u%p for u in V[r]] for r in A+(self.z,)]
        nodal=[sum(B.coeff(C5[r],4)*fit[i][j] for i,r in enumerate(A))%p for j in range(5)]
        extra=[(fit[5][j]-B.ev(B.interp(self.A4,[fit[i][j] for i in range(4)]),self.z))%p
               for j in range(5)]
        grid=[first,nodal,extra]
        leading=B.det([row[:3] for row in grid])
        assert leading
        self.rank=leading
        self.P0=self.basis(grid,4)
        self.Pi=self.basis(grid,3)
        self.T0=self.T(self.P0)
        self.Ti=self.T(self.Pi)
        assert len(self.T0)==len(self.Ti)==4
        assert B.gcd(self.T0,self.Ti)==[1]
    def basis(self,grid,k):
        B=self.B
        out=[]
        for j in range(3):
            M=[row[:3] for row in grid]
            for i,row in enumerate(M):row[j]=-grid[i][k]
            out.append(B.det(M))
        out += [0]*(k-3)+[self.rank]
        assert all(sum(v*w for v,w in zip(row,out))%B.p==0 for row in grid)
        return out
    def T(self,P):
        B=self.B
        Y={r:self.I5[r]*B.ev(P,1-r)*self.rho[r]%B.p for r in self.rs}
        f=B.interp(self.A,[Y[r] for r in self.A])
        assert len(f)<=4 and B.ev(f,self.z)==Y[self.z]
        return f
    def Vfun(self,r):
        B=self.B
        return B.sub(B.sc(self.Ti,self.rho[r]*B.ev(self.P0,1-r)),
                     B.sc(self.T0,self.rho[r]*B.ev(self.Pi,1-r)))

def zero_head(t):
    B=t.B
    h8=B.add(B.leg(6),B.leg(7))
    h9=B.add(B.leg(5),B.leg(6))
    h=B.ev(h8,t.alpha)
    assert h
    ja=B.sub(B.sc(h9,h),B.sc(h8,B.ev(h9,t.alpha)))
    def polys(P):
        I0=B.integral(B.mul([0,-t.alpha,1],P))
        I1=B.integral([0]+B.mul([0,-t.alpha,1],P))
        K0=B.sub(B.sc(I0,h),B.sc(h8,B.ev(I0,t.alpha)))
        K1=B.sub(B.sc(I1,h),B.sc(h8,B.ev(I1,t.alpha)))
        return K1,K0
    def matrix(cols,P,n):
        cols=[B.rem(g,P) for g in cols]
        return [[B.coeff(g,i) for g in cols] for i in range(n)]
    def checks(P):
        K1,K0=polys(P)
        mat=matrix((K1,K0,G,[0]+G),P,4)
        d1=B.det(mat)
        dk=B.det(matrix((ja,G,[0]+G,[0,0]+G),P,4))
        extra=[B.ev(K1,t.beta),B.ev(K0,t.beta),0,0]
        es=[B.det(mat[:i]+mat[i+1:]+[extra]) for i in range(4)]
        return d1,dk,*es
    zs=list(range(8))
    ps=[B.interp(zs,vs) for vs in zip(*(checks(B.add(t.P0,B.sc(t.Pi,z))) for z in zs))]
    assert tuple(B.ev(f,8) for f in ps)==checks(B.add(t.P0,B.sc(t.Pi,8)))
    assert [len(f)-1 for f in ps]==[7,6,7,7,7,7]
    f0=[B.ev(P,0) for P in (t.P0,t.Pi)]
    fa=[B.ev(P,t.alpha) for P in (t.P0,t.Pi)]
    assert f0[1] and fa[1] and B.gcd(f0,fa)==[1]
    forb=B.mul(f0,fa)
    assert B.gcd(B.exact(ps[0],forb),B.exact(ps[1],forb))==[1]
    assert B.multiplegcd([ps[0]]+ps[2:])==[1]
    K1,K0=polys(t.Pi)
    gd=B.det(matrix((K1,K0,G),t.Pi,3))
    assert gd
    return [gd]+[f[-1] for f in ps]

def one_head(t):
    B=t.B
    a,b=t.A4[:2]
    vf={r:t.Vfun(r) for r in t.A}
    assert all(B.ev(vf[r],r)==0 for r in t.A)
    gamma=B.exact(vf[a],B.hull([a,b]))
    assert len(gamma)==2
    assert B.gcd(vf[a],vf[b])==B.sc(vf[a],B.inv(vf[a][-1]))
    def y_eq(fs):
        return B.powersum([0]*i+f for i,f in enumerate(fs))
    C=B.cardinal(t.A4)
    Us=[B.powersum(B.sc(vf[r],B.coeff(C[r],j)*t.I4[r]) for r in t.A4)
        for j in range(4)]
    u=Us[-1]
    U=y_eq(Us)
    def mixed(X):
        C=B.cardinal(X)
        vs=[[] for _ in X]
        for r in X:
            L=B.sc([0]+C[r],B.inv(r))
            numer=B.mul([r,-1],B.product(vf[s] for s in X if s!=r))
            for s in X:
                z=B.sc(B.mul(numer,vf[s]),B.J(L,s))
                for j,c in enumerate(C[s]):vs[j]=B.add(vs[j],B.sc(z,c))
        return vs
    U4,U5=mixed(t.A4),mixed(t.A)
    v,w=U5[-1],U5[-2]
    c4=B.sub(B.mul(U4[-1],U),B.mul(u,y_eq(U4)))
    c5=B.add(B.product((v,u,t.F4)),B.mul(B.add(B.mul([sum(t.A),-1],v),w),U))
    c5b=B.sub(B.product(([-t.e,1],v,U)),B.mul(u,y_eq(U5)))
    assert [len(x)-1 for x in (c4,c5,c5b)]==[18,22,22]
    fixed=B.product((t.F4,t.F4,gamma))
    cs=[B.exact(f,fixed) for f in (c4,c5,c5b)]
    assert [len(f)-1 for f in cs]==[9,13,13]
    assert B.multiplegcd(cs)==[1]
    return [B.result(t.T0,t.Ti),gamma[-1]]+[f[-1] for f in cs]

def two_three_heads(t):
    B=t.B
    p=B.p
    X=t.A4
    M=[[t.I4[r],r*t.I4[r]%p,t.I5[r],r*t.I5[r]%p] for r in X]
    d=B.det(M)
    assert d
    def cr(j):
        C=[row[:] for row in M]
        for i,r in enumerate(X):C[i][j]=r**2*t.I4[r]%p
        return B.det(C)*B.inv(d)%p
    v0,vs=cr(0),cr(1)
    Q=[-v0%p,-vs%p,1]
    red=lambda f:B.rem(f,Q)
    add=lambda f,g:red(B.add(f,g))
    mul=lambda f,g:red(B.mul(f,g))
    T=[red(B.sub(B.sc(t.Ti,B.coeff(t.T0,j)),B.sc(t.T0,B.coeff(t.Ti,j)))) for j in range(4)]
    M2=[[],[],T[-1]]
    for j in [1,0]:M2[j]=add(T[j+1],mul([0,1],M2[j+1]))
    assert not add(T[0],mul([0,1],M2[0]))
    V={r:red(t.Vfun(r)) for r in t.A}
    Cs=B.cardinal(t.A)
    S=[[] for _ in t.A]
    for r in t.A:
        L=B.sc([0]+Cs[r],B.inv(r))
        factor=B.powersum(B.sc(f,pow(r,i,p)) for i,f in enumerate(M2))
        for s in t.A:
            if s!=r:factor=mul(factor,V[s])
        for s in t.A:
            z=B.sc(mul(mul(factor,V[s]),[vs-s,-1]),B.J(L,s))
            for j,c in enumerate(Cs[s]):S[j]=add(S[j],B.sc(z,c))
    for j in reversed(range(2,5)):
        lead=S[j]
        S=[mul(M2[-1],f) for f in S]
        for k,f in enumerate(M2):S[j-2+k]=add(S[j-2+k],B.sc(mul(lead,f),-1))
        assert not S[j]
    assert B.multiplegcd((Q,S[0],S[1]))==[1]
    assert all(len(s)==2 for s in S[:2])
    return [d,B.result(Q,S[0]),B.result(Q,S[1]),B.result(Q,M2[-1])]

def run(p):
    B,R,W=setup(p)
    products=[[1]*7,[1]*5,[1]*4]
    n=0
    for A in permutations(R,5):
        t=Tuple(B,R,W,A)
        for i,f in enumerate((zero_head,one_head,two_three_heads)):
            vs=f(t)
            products[i]=[u*v%p for u,v in zip(products[i],vs)]
        n+=1
    assert n==720 and products==EXPECTED[p], (p,n,products)
    print(p,n,"zero-head products",products[0])
    print(p,n,"one-head products",products[1])
    print(p,n,"two/three-head products",products[2])

if __name__=="__main__":
    for p in ROOTS:
        run(p)
