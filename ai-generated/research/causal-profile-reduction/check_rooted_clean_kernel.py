"""Exact arithmetic controls for the clean-block Volterra pencil."""
from sympy import Matrix, Rational as q, diag, zeros, ones
from functools import lru_cache

@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    T=[(m,t) for m in range(1,n) for t in trees(m)]
    def descend(cnt,i):
        if not cnt:
            yield ()
        else:
            for j in range(i,len(T)):
                m,t=T[j]
                if m>cnt:break
                for d in descend(cnt-m,j):yield (t,)+d
    return tuple(descend(n-1,0))
def size(t):return 1+sum(map(size,t))
def fac(t):
    out=size(t)
    for c in t:out*=fac(c)
    return out
def verify(a,b,p):
    @lru_cache(None)
    def phi(t):
        out=ones(a.rows,1)
        for d in t:out=out.multiply_elementwise(a*phi(d))
        return out
    for n in range(1,p+1):
        for t in trees(n):assert (b*phi(t))[0]==q(1,fac(t))

# Implicit midpoint extrapolated at levels 1,2 gives exact order 4.
base=Matrix([[q(1,2),0,0],[0,q(1,4),0],[0,q(1,2),q(1,4)]])
a=base[0,0]
for m in range(1,7):
    A=zeros(3+2*m); A[:3,:3]=base
    for i in range(3,3+m):A[i,0]=a
    for i in range(3+m,3+2*m):A[i,0]=8*a/3; A[i,i]=4*a/3
    b=Matrix([[q(-1,3),q(2,3),q(2,3)]+[0]*(2*m)])
    verify(A,b,4)
    n=A.rows; c=A*ones(n,1); C=diag(*c)
    M=C*A-A*C-A*A; g=A*c-(C*c)/2
    S=[i for i,u in enumerate(g) if u==0]
    assert S==list(range(3+m,3+2*m))
    assert n-M.rank()==m and n-diag(*g).rank()==m
    assert M.extract(S,S).det()!=0 and (M+diag(*g)).det()!=0
    print('m',m,'tree tests:',sum(len(trees(j)) for j in range(1,5)),
          'separate nullities',m,m,'combined',0)

for P in range(1,1001):
    a=[min(j+1,P-j) for j in range(P)]
    assert sum(a)==(P+1)**2//4
    assert max(sum(a[0::2]),sum(a[1::2]))==(sum(a)+1)//2
print('all arithmetic checks passed')
