#!/usr/bin/env python3
"""Exact no-head-through-sixth DIRK14: monomial and spectral pole guards."""
from itertools import combinations, permutations
from math import comb, isqrt, prod

D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D
ROOTS = {202751:[8122,39185,86172,116580,163567,194630],
         202987:[9318,19286,22445,180543,183702,193670]}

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



EXPECTED = {202751:[192571,32358,83481,170185,101027,84751],
            202987:[97451,14003,167988,125980,1400,74415]}

def norm(B,f,h):
    cols=[B.rem([0]*i+h,f) for i in range(len(f)-1)]
    return B.det([[B.coeff(col,i) for col in cols] for i in range(len(f)-1)])

def replay(p):
    B,R,g=setup(p)
    L=B.cardinal(R)
    C={r:B.sc([0]+L[r],B.inv(r)) for r in R}
    B6=[[B.J(C[s],r) for s in R] for r in R]
    lcs=[B.coeff(L[r],5) for r in R]
    assert all(lcs)
    mon=[1]*3; spec=[1]*3
    mc=sc=0
    for j in range(1,4):
        rho={r:B.inv(r**j) for r in R}
        Q=B.interp(R,[rho[r]*B.inv(g[r])%p for r in R])
        for a,b in permutations(R,2):
            A=a**3*(a-2*b)*rho[a]%p
            Bt=b**3*(2*a-b)*rho[b]%p
            den=(A+Bt)%p
            num=(A*b+Bt*a)%p
            h=sum(B.coeff(Q,i)*num**i*den**(5-i) for i in range(6))%p
            assert h
            mon[j-1]=mon[j-1]*h%p
            mc+=1
    for z in R:
        j=R.index(z)
        def cofactors(u):
            M=[[(x-u*(r-z)*(i==k))%p for k,x in enumerate(row)]
               for i,(r,row) in enumerate(zip(R,B6))]
            cr=[(-1)**(i+j)*B.det([row[:j]+row[j+1:]
                                  for h,row in enumerate(M) if h!=i])%p
                for i in range(6)]
            return (B.det(M),*cr)
        f,*a=[B.interp(list(range(6)),vs)
              for vs in zip(*(cofactors(t) for t in range(6)))]
        assert tuple(B.ev(v,6) for v in [f]+a)==cofactors(6)
        assert len(f)==6
        guard=norm(B,f,a[j])
        assert guard
        spec[0]=spec[0]*f[-1]%p
        spec[1]=spec[1]*guard%p
        rho=[B.sc(v,B.inv(vl)) for v,vl in zip(a,lcs)]
        Q=[B.powersum(B.sc(rho[i],B.coeff(L[r],k)*B.inv(g[r]))
                      for i,r in enumerate(R)) for k in range(6)]
        for i,k in permutations(range(6),2):
            r,s=R[i],R[k]
            A=B.sc(rho[i],r**3*(r-2*s))
            Bt=B.sc(rho[k],s**3*(2*r-s))
            den=B.add(A,Bt)
            num=B.add(B.sc(A,s),B.sc(Bt,r))
            dp,np=[[1]],[[1]]
            for _ in range(5):
                dp.append(B.rem(B.mul(dp[-1],den),f))
                np.append(B.rem(B.mul(np[-1],num),f))
            h=B.rem(B.powersum(B.product((Q[k],np[k],dp[5-k]))
                               for k in range(6)),f)
            dh=norm(B,f,h)
            assert dh
            spec[2]=spec[2]*dh%p
            sc+=1
    assert mc==90 and sc==180
    assert mon+spec==EXPECTED[p]
    print(f'{p}: {mc} monomial and {sc} spectral guards; products {mon+spec}')

if __name__=='__main__':
    for p in ROOTS: replay(p)
