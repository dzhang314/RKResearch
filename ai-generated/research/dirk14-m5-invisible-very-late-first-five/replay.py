#!/usr/bin/env python3
"""Exact remaining invisible-pole early-head refusals at the split primes."""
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

def trycase(p):
 B,R,rho=setup(p)
 n=0;prodvec=[1]*5
 for A in permutations(R,5):
  X=A[:4];e=A[-1]
  I4=lambda r:B.J([0]+B.hull(X),r)
  I5=lambda r:B.J([0]+B.hull(A),r)
  E=[[I5(r),I4(r),r*I4(r)%p,r*r*I4(r)%p] for r in X]
  D=[[I5(r),r*I5(r)%p,I4(r),r*I4(r)%p] for r in X]
  de=B.det(E);dd=B.det(D)
  assert dd and de
  assert all(I4(r) for r in X) and all(I5(r) for r in A)
  def cr(i):
   mat=[row[:] for row in E]
   for j,r in enumerate(X):mat[j][i]=r*I5(r)%p
   return B.det(mat)*B.inv(de)%p
  xi,c0,c1,c2=[cr(k) for k in range(4)]
  Q=[c0,c1,c2]
  assert all((r-xi)%p for r in X) and B.ev(Q,e)
  vs=[I4(r)*B.inv(r-xi)%p for r in X]+[I5(e)*B.inv(B.ev(Q,e))%p]
  P=B.interp([0]+list(A),[0]+vs)
  rows=[[1,r,B.J(P,r)*B.inv(v)%p] for r,v in zip(A,vs)]
  t1=B.det(rows[:3])
  t2=B.det(rows[1:4])
  t3=B.det(rows[2:])
  prodvec=[u*v%p for u,v in zip(prodvec,[de,dd,t1,t2,t3])]
  assert t1 and t2 and t3 and c2
  n+=1
 assert n==720
 return prodvec

def monoms(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]

def pmul(f,g,p):
    out={}
    for a,x in f.items():
        if not x:continue
        for b,y in g.items():
            if not y:continue
            k=tuple(u+v for u,v in zip(a,b))
            out[k]=(out.get(k,0)+x*y)%p
    return {k:v for k,v in out.items() if v}

def echelon(a,p):
    a=[r[:] for r in a]
    k=0
    product=1
    for j in range(len(a[0])):
        i=next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:continue
        a[k],a[i]=a[i],a[k]
        z=a[k][j]
        product=product*z%p
        v=pow(z,-1,p)
        for i in range(k+1,len(a)):
            if a[i][j]:
                c=v*a[i][j]%p
                a[i][j:]=[(u-c*w)%p for u,w in zip(a[i][j:],a[k][j:])]
        k+=1
        if k==len(a):break
    return k,product

def one_head(p):
    B,R,_=setup(p)
    guardprod=extraprod=rankprod=1
    n=0
    for X in combinations(R,4):
        F4=B.hull(X)
        I4=lambda r:B.J([0]+F4,r)
        assert all(I4(r) for r in X)
        for e in R:
            if e in X:continue
            A=X+(e,)
            F5=B.hull(A)
            I5=lambda r:B.J([0]+F5,r)
            assert all(I5(r) for r in A)
            a3=B.cardinal(X)
            L=[[pow(r,j,p)*B.inv(I4(r))%p for j in range(3)] for r in X]
            L.append([sum(B.ev(a3[r],e)*I5(r)*w for r,w in zip(X,col))*B.inv(I5(e))%p
                      for col in zip(*L)])
            guards=[B.det([L[i] for i in U]) for U in combinations(range(5),3)]
            qeval=[1,e,e*e%p]
            extra=[B.det([L[-1],qeval,L[i]]) for i in range(4)]
            assert all(guards) and all(extra)
            guardprod=guardprod*prod(guards)%p
            extraprod=extraprod*prod(extra)%p
            xyz=[(1,0,0),(0,1,0),(0,0,1)]
            lin=[dict(zip(xyz,x)) for x in L]
            C=B.cardinal(A)
            Ak={r:B.sc([0]+C[r],B.inv(r)) for r in A}
            c={r:B.coeff(C[r],4) for r in A}
            product=[]
            for j in range(5):
                z={(0,0,0):1}
                for i in range(5):
                    if i!=j:z=pmul(z,lin[i],p)
                product.append(z)
            forms=[]
            for k,m in [(0,0),(0,1),(1,0),(1,1),(2,0)]:
                g={}
                for j,r in enumerate(A):
                    for i,v in enumerate(A):
                        a=c[v]*pow(v,m,p)*B.J(Ak[r],v)*pow(r,k,p)%p
                        for ex,w in pmul(lin[i],product[j],p).items():
                            g[ex]=(g.get(ex,0)+a*w)%p
                forms.append(g)
            cols=monoms(8)
            rows=[]
            for g in forms:
                for f in monoms(3):
                    S=pmul(g,{f:1},p)
                    rows.append([S.get(x,0) for x in cols])
            r,pv=echelon(rows,p)
            assert len(cols)==45 and len(rows)==50 and r==34, (p,A,r)
            rankprod=rankprod*pv%p
            n+=1
    assert n==30
    return guardprod,extraprod,rankprod

if __name__=="__main__":
    EXPECTED = {202751:([43423,867,94146,94146,175632],(38209,196467,186541)),
                202987:([156085,65024,150549,150549,133420],(140121,87483,149838))}
    for p in ROOTS:
        r2,r1=trycase(p),one_head(p)
        assert (r2,r1)==EXPECTED[p], (p,r2,r1)
        print(p, "720 ordered two/three-head products:", *r2)
        print(p, "30 single-head reciprocal lines, extra point, rank pivots:", *r1)
