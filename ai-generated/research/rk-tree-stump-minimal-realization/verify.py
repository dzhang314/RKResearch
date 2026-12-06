#!/usr/bin/env python3
"""Exact filtered spans and degree-defect distinction constructions."""
import gmpy2 as G
from math import comb,factorial
from heapq import heappush,heappop
from itertools import count
Q=G.mpq

def dot(a,b):return sum((x*y for x,y in zip(a,b)if x and y),Q(0))
def mv(A,v):return tuple(dot(r,v)for r in A)
def rm(v,A):return tuple(dot(v,c)for c in zip(*A))
def mul(a,b):return tuple(x*y for x,y in zip(a,b))
def one(n):return (Q(1),)*n

class Span:
    def __init__(self,n):self.n=n;self.piv={}
    def add(self,z):
        w=list(z)
        for i,a in sorted(self.piv.items()):
            if w[i]:
                c=w[i];w=[x-c*y for x,y in zip(w,a)]
        for i,x in enumerate(w):
            if x:self.piv[i]=[v/x for v in w];return True
        return False

def filtered(apply,n,output=None):
    """Ascending grade basis; generated operations reference accepted originals."""
    S=Span(n);B=[];heap=[];serial=count()
    def add(g,v):heappush(heap,(g,next(serial),v))
    add(0,one(n))
    while heap:
        g,_,v=heappop(heap)
        if not S.add(v):continue
        B.append((g,v))
        if output is not None and output(v):return g+1,B
        add(g+1,apply(v))
        if g:
            for h,w in B:
                if h:add(g+h,mul(v,w))
    return None,B

def pair_diff(A,b,B,c):
    n=len(A);m=len(B)
    return filtered(lambda v:mv(A,v[:n])+mv(B,v[n:]),n+m,lambda v:dot(b,v[:n])-dot(c,v[n:]))

def distributions(k):
    # Alternating binomial weights at 2k equally spaced rational interior nodes.
    d=2*k-1;D=Q(2)**(d-1)
    P=[(Q(i+1,2*k+1),Q(comb(d,i))/D)for i in range(2*k)if i%2==1]
    N=[(Q(i+1,2*k+1),Q(comb(d,i))/D)for i in range(2*k)if i%2==0]
    assert all(Q(0)<x<Q(1) and w>0 for x,w in P+N)
    J=lambda v,m:sum((w*x**m for x,w in v),Q(0))
    assert J(P,0)==J(N,0)==1
    assert all(J(P,m)==J(N,m)for m in range(d))
    hi=J(P,d)-J(N,d);assert hi==Q(factorial(d),(2*k+1)**d)/D and hi
    return P,N,hi

def tableau(L,m,tail):
    k=len(tail);s=L+3*m+k;A=[[Q(0)]*s for _ in range(s)]
    for i in range(1,L):A[i][i-1]=Q(1)
    def row(i,ell,x):
        A[i][0]+=10*ell
        if ell==1:
            if L==1:A[i][0]+=2+x
            else:A[i][L-1]+=2+x;A[i][L-2]+=2-x
        else:
            j=L+3*(ell-2)
            for q,z in enumerate((5+x,5-2*x,5+x)):A[i][j+q]+=z
    for ell in range(1,m+1):
        for j in range(3):row(L+3*(ell-1)+j,ell,Q(j))
    for i,(x,w)in enumerate(tail):row(L+3*m+i,m+1,x)
    b=(Q(1,2*(L+3*m)),)*(L+3*m)+tuple(w/2 for x,w in tail)
    A=tuple(map(tuple,A));assert all(v>=0 for row in A for v in row)and all(x>0 for x in b)and sum(b)==1
    assert all(not A[i][j]for i in range(s)for j in range(i,s))
    return A,b

def polynomial(A,b):
    v=one(len(A));z=[]
    for j in range(len(A)):z.append(dot(b,v));v=mv(A,v)
    assert not any(v)
    return tuple(z)

def witness(A,L,m,k):
    v=one(len(A));g=0
    for _ in range(L):v=mv(A,v);g+=1
    for _ in range(m):v=mv(A,mul(v,v));g=2*g+1
    power=2*k-1
    return tuple(x**power for x in v),1+power*g,v

def grade_bounds(A,b,r):
    """Replay the constructive reachability/generator/reverse-span bounds."""
    s=len(A);S=Span(s);V=[];gen=[];v=one(s);g=0
    while S.add(v):V.append((g,v));gen.append((g,v));v=mv(A,v);g+=1
    k=len(V);assert k>=r
    # Add either a new A-image (also a generator) or a product. Every
    # insertion retains a real tree and a grade, not a fitted vector.
    while True:
        found=False
        for g,v in V[:]:
            z=mv(A,v)
            if S.add(z):V.append((g+1,z));gen.append((g+1,z));found=True;break
        if found:continue
        for i,(g,v)in enumerate(V[:]):
            for h,w in V[i:]:
                z=mul(v,w)
                if S.add(z):V.append((g+h,z));found=True;break
            if found:break
        if not found:break
    n=len(V);M=1+max(g for g,v in V);J=1+max(g for g,v in gen);assert M<=1+2**(n-k)*(k-1)
    assert J<= (k if n-k<=1 else 2**(n-k-1)*(k-1)+2)
    # Work on linear functionals restricted to the reachable space.
    O=Span(n);R=[];w=b;c=0
    pair=lambda w:tuple(dot(w,v)for g,v in V)
    while O.add(pair(w)):R.append((c,w));w=rm(w,A);c+=1
    l=len(R);assert l>=r
    while True:
        found=False
        for c,w in R[:]:
            z=rm(w,A)
            if O.add(pair(z)):R.append((c+1,z));found=True;break
            for g,v in gen:
                z=mul(w,v)
                if O.add(pair(z)):R.append((c+g,z));found=True;break
            if found:break
        if not found:break
    N=max(c for c,w in R);assert N<=l-1+(len(R)-l)*max(1,J-1)
    d=s-r
    if d==1:
        assert J<=r and N<=r
    if d>=2:assert J<=2**(d-1)*(r-1)+2
    return (n,k,M,J,len(R),l,N)

def upper(s,r):
    d=s-r
    if not d:return 2*s-1
    if d==1:return 4*r-2
    J=2**(d-1)*(r-1)+2;M=1+2**d*(r-1);N=r-1+d*(J-1)
    return N+M+J-1

def run():
    ct=0
    for L in (1,2,4,7):
        for m in (0,1,2,3,4):
            for k in (2,3,4):
                if L+3*m+k>23:continue
                P,N,hi=distributions(k);A,b=tableau(L,m,P);B,c=tableau(L,m,N);s=len(A);r=L+m+1;d=s-r
                p=polynomial(A,b);q=polynomial(B,c);assert p==q and p[r-1]>0 and not any(p[r:])
                t,order,v=witness(A,L,m,k);u,oo,w=witness(B,L,m,k)
                assert order==oo==(2*k-1)*(2**m*(L+1)-1)+1
                slope=(v[-1]-v[-2])/(P[-1][0]-P[-2][0]);assert slope
                expect=hi*slope**(2*k-1)/2;actual=dot(b,t)-dot(c,u);assert actual==expect and actual
                first,E=pair_diff(A,b,B,c);assert first==order,(L,m,k,first,order)
                a=grade_bounds(A,b,r);bb=grade_bounds(B,c,r);assert a[0]==bb[0]==s and a[4]==bb[4]==s
                assert order<=upper(s,r)
                print(f'L={L} m={m} k={k}  s={s} r={r} d={d}  exact first={order} upper={upper(s,r)}  ranks={len(E)}  M/G/N={a[2]}/{a[3]}/{a[6]}  witness bits={actual.numerator.bit_length()}/{actual.denominator.bit_length()}',flush=True);ct+=1
    # Nonidentical but B-series equivalent: duplicate the final stage of a
    # full-degree chain and split its output weight.
    for r in range(2,9):
        A=tuple(tuple(Q(i==j+1)for j in range(r))for i in range(r));b=(Q(1,r),)*r
        B=tuple(row+(Q(0),)for row in A)+(A[-1]+(Q(0),),);c=b[:-1]+(b[-1]/2,b[-1]/2)
        f,E=pair_diff(A,b,B,c);assert f is None
        print('equivalent terminal duplication degree',r,'paired reachable dimension',len(E))
    print('exact construction/filtration/bound cases',ct)
if __name__=='__main__':run()
