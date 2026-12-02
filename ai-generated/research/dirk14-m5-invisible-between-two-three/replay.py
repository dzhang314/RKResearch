#!/usr/bin/env python3
"""Two/three heads between the fifth and sixth: fixed exact replay."""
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


def mons(n,d):
 if n==1:return [(d,)]
 return [(i,)+t for i in range(d+1) for t in mons(n-1,d-i)]
def pmul(f,g,p):
 out={}
 for a,x in f.items():
  if not x:continue
  for b,y in g.items():
   if not y:continue
   k=tuple(u+v for u,v in zip(a,b))
   out[k]=(out.get(k,0)+x*y)%p
 return {k:v for k,v in out.items() if v}
def rank(a,p):
 a=[r[:] for r in a];k=0;product=1
 for j in range(len(a[0])):
  i=next((i for i in range(k,len(a)) if a[i][j]),None)
  if i is None:continue
  a[k],a[i]=a[i],a[k];v=pow(a[k][j],-1,p)
  row=a[k];product=product*row[j]%p
  for i in range(k+1,len(a)):
   if a[i][j]:
    c=v*a[i][j]%p
    a[i][j:]=[(u-c*w)%p for u,w in zip(a[i][j:],row[j:])]
  k+=1
  if k==len(a):break
 return k,product

EXPECTED = {202751:[153973,136784,195848,168363,197796],
            202987:[198795,2897,126927,8024,134992]}

def gates(p):
    B,R,_=setup(p)
    totals=[1]*5
    count=0
    for X in combinations(R,5):
        c=B.cardinal(X)
        anchored={r:B.sc([0]+c[r],B.inv(r)) for r in X}
        I=B.integral([0]+B.hull(X))
        Ip={r:B.ev(I,r) for r in X}
        assert all(Ip.values())
        count+=1
        for t,K in [(2,[(0,0),(0,1),(0,2),(1,0),(1,1)]),
                    (3,[(0,0),(0,1)])]:
            n=5-t
            L=[[pow(r,j,p)*B.inv(Ip[r])%p for j in range(n)] for r in X]
            unit=[tuple(int(i==j) for j in range(n)) for i in range(n)]
            ls=[dict(zip(unit,l)) for l in L]
            products=[]
            for j in range(5):
                v={(0,)*n:1}
                for i in range(5):
                    if i!=j: v=pmul(v,ls[i],p)
                products.append(v)
            gs=[]
            for k,m in K:
                z={}
                for i,r in enumerate(X):
                    a=B.coeff(c[r],4)*pow(r,m,p)%p
                    for j,s in enumerate(X):
                        b=a*B.J(anchored[s],r)*pow(s,k,p)%p
                        for l,v in pmul(ls[i],products[j],p).items():
                            z[l]=(z.get(l,0)+b*v)%p
                gs.append(z)

            if t==3:
                f,g=[B.trim([z.get((5-i,i),0) for i in range(6)]) for z in gs]
                assert len(f)==len(g)==6
                det=B.result(f,g)
                assert det
                for i,a in enumerate([f[-1],g[-1],det],2):
                    totals[i]=totals[i]*a%p
            else:
                for J in combinations(range(5),3):
                    d0=B.det([L[i] for i in J])
                    assert d0
                    totals[0]=totals[0]*d0%p
                D7=mons(n,7); rows=[]
                for g in gs:
                    for z in mons(n,2):
                        P=pmul(g,{z:1},p)
                        rows.append([P.get(l,0) for l in D7])
                assert len(D7)==36 and len(rows)==30
                rk,cert=rank(rows,p)
                assert rk==26 and cert
                totals[1]=totals[1]*cert%p
    assert count==6
    assert totals==EXPECTED[p]
    print(f"{p}: {count} clean sets; two-head rank 26; three-head binary resultant; products = {totals}")

if __name__ == '__main__':
    for p in ROOTS: gates(p)
