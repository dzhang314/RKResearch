#!/usr/bin/env python3
"""Fixed clean Jacobi/contact guards for the four-head diagonal refund."""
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



def replay(p):
    B,R,g=setup(p)
    F6=B.hull(R)
    result=1
    n=0
    for X in combinations(R,5):
        z=next(r for r in R if r not in X)
        I=B.integral([0]+B.hull(X))
        Ir={r:B.ev(I,r) for r in R}
        assert all(Ir.values())
        h8=B.add(B.leg(6),B.leg(7))
        assert B.ev(h8,1-z)
        k=B.inv(56**2*429)
        assert all(g[r]*B.J([0]+F6,r)%p==k for r in R)
        m=[[Ir[r],r*Ir[r]%p,B.inv(g[r])] for r in X]
        pivs=[B.det([m[i] for i in J]) for J in combinations(range(5),3)]
        first=next((d for d in pivs if d),0)
        assert first
        result=result*first%p
        n+=1
    assert n==6
    assert result=={202751:84629,202987:42738}[p]
    print(f'{p}: six five-node sets and Jacobi guards; rank-minor product {result}')
if __name__ == '__main__':
    for p in ROOTS:replay(p)
