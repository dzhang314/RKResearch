#!/usr/bin/env python3
"""Exact rational and composite-ring replay of the full-chain coordinate chart."""
from fractions import Fraction as Q
from math import factorial,gcd
from functools import cache
from random import Random

class Ring:
    def __init__(self,n=None):self.n=n
    def z(self,x):return Q(x)if self.n is None else int(x)%self.n
    def inv(self,x):return 1/x if self.n is None else pow(x,-1,self.n)
    def dot(self,a,b):return self.z(sum(x*y for x,y in zip(a,b)))
    def mul(self,A,B):return tuple(tuple(self.dot(a,b)for b in zip(*B))for a in A)
    def mv(self,A,x):return tuple(self.dot(a,x)for a in A)
    def inv_lower(self,A):
        s=len(A);B=[[self.z(0)]*s for _ in range(s)]
        for i in range(s):
            for j in range(i+1):B[i][j]=self.z((int(i==j)-self.dot(A[i][:i],[B[k][j]for k in range(i)]))*self.inv(A[i][i]))
        return tuple(map(tuple,B))

def chain(n):return ()if n==0 else (chain(n-1),)
def fork(s,i,j):
    t=tuple(sorted((chain(i-1),chain(j-1)))) if i and j else chain(i+j)
    for _ in range(s-1-i):t=(t,)
    return t
@cache
def size(t):return 1+sum(map(size,t))

def measure(R,A,b):
    s=len(A);one=tuple(R.z(1)for _ in range(s))
    @cache
    def W(t):
        v=one
        for ch in t:v=tuple(R.z(x*y)for x,y in zip(v,R.mv(A,W(ch))))
        return v
    def w(t):return R.dot(b,W(t))
    r=tuple(w(chain(j))for j in range(s));g={}
    for i in range(1,s):
        for j in range(1,i+1):
            t=fork(s,i,j);assert size(t)==s+j
            g[i,j]=w(t)
    return r,g,W,w

def recover(R,r,g):
    s=len(r);x=R.inv(r[-1])
    E=tuple(tuple(R.z(1)if not j else R.z(x*g[i,j])if j<=i else R.z(0)for j in range(s))for i in range(s));Ei=R.inv_lower(E)
    J=tuple(tuple(R.z(i==j+1)for j in range(s))for i in range(s))
    A=R.mul(R.mul(E,J),Ei);b=tuple(R.dot(r,col)for col in zip(*Ei))
    return A,b,E

def chart():
    rnd=Random(142857);count=0
    for n in (None,2,8,12,15,21,35):
        R=Ring(n)
        def anyv():return Q(rnd.randint(-6,6),rnd.randint(1,7))if n is None else rnd.randrange(n)
        def unitv():
            while True:
                x=anyv()
                if (x!=0 if n is None else gcd(x,n)==1):return x
        for s in range(1,21):
            for _ in range(2):
                A=tuple(tuple(R.z(0)if j>=i else unitv()if i==j+1 else anyv()for j in range(s))for i in range(s));b=tuple(anyv()for _ in range(s-1))+(unitv(),)
                r,g,_,_=measure(R,A,b);B,z,E=recover(R,r,g);assert B==A and z==b,(n,s)
                e=tuple(R.z(1)for _ in range(s))
                for j in range(s):assert tuple(row[j]for row in E)==e;e=R.mv(A,e)
                assert not any(e)
                # Arbitrary coordinate tuple, no original tableau.
                r=tuple(anyv()for _ in range(s-1))+(unitv(),)
                g={(i,j):unitv()if i==j else anyv()for i in range(1,s)for j in range(1,i+1)}
                A,b,E=recover(R,r,g);rr,gg,_,_=measure(R,A,b);assert (r,g)==(rr,gg),(n,s)
                assert all(not A[i][j]for i in range(s)for j in range(i,s));count+=2
    print('Exact roundtrip coordinate charts:',count,'rational and rings Z/nZ (including characteristic two/composite zero divisors), s1..20')

@cache
def trees(n):
    if n==1:return ((),)
    candidates=tuple(sorted(t for m in range(1,n)for t in trees(m)))
    def gen(k,left):
        if not left:yield ();return
        for i in range(k,len(candidates)):
            t=candidates[i];m=size(t)
            if m<=left:
                for u in gen(i,left-m):yield (t,)+u
    return tuple(gen(0,n-1))

def example(s,x):
    A=[[Q(0)]*s for _ in range(s)]
    for i in range(1,s-1):A[i][i-1]=Q(1)
    A[s-1][s-2]=x
    if s>=3:A[s-1][s-3]=1-x
    r=tuple(Q(1,factorial(i+1))for i in range(s));b=tuple(r[i]-r[i+1]for i in range(s-2))+(r[-2]-r[-1]/x,r[-1]/x)
    return tuple(map(tuple,A)),b,r

def sharp():
    R=Ring();counts=[]
    for s in range(2,21):
        allmaps=[]
        for x in (Q(2,3),Q(3,4)):
            A,b,r=example(s,x);rr,g,W,w=measure(R,A,b);assert rr==r and all(v>0 for v in b)and all(v>=0 for row in A for v in row)
            E=tuple(W(chain(i))for i in range(s))
            for j in range(s):
                for k in range(s):
                    pp=tuple(y*z for y,z in zip(E[j],E[k]));target=tuple(x*y for y in E[-1])if j==k==s-1 else E[max(j,k)]
                    assert pp==target
            t=fork(s,s-1,s-1);assert size(t)==2*s-1 and w(t)==r[-1]*x
            allmaps.append((g,W,w))
        # All selected moments except the very last coordinate agree.
        assert {k for k in allmaps[0][0]if allmaps[0][0][k]!=allmaps[1][0][k]}=={(s-1,s-1)}
        if s<=7:
            w0,w1=allmaps[0][2],allmaps[1][2];n=0
            for m in range(1,2*s-1):
                for t in trees(m):assert w0(t)==w1(t),(s,m,t);n+=1
            # At the cutoff compare all trees, not just the distinguished one.
            dif=[t for t in trees(2*s-1)if w0(t)!=w1(t)]
            assert dif==[fork(s,s-1,s-1)],(s,len(dif));counts.append((s,n,len(trees(2*s-1)),len(dif)))
    print('Exact positive rational full-degree sharp examples, s2..20; all basis products and witness trees.')
    for s,n,m,d in counts:print(s,'all lower trees',n,'cutoff trees',m,'disagreements',d)
if __name__=='__main__':chart();sharp()
