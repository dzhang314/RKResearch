import random
import sympy as S
from functools import lru_cache
rng=random.Random(5085)
def hull(A,C,cols):
    H=S.Matrix.hstack(*cols)
    H=S.Matrix.hstack(*H.columnspace()) if H.rank() else S.zeros(A.rows,0)
    while H.cols:
        G=H.row_join(A*H).row_join(C*H)
        cols=G.columnspace()
        if len(cols)==H.cols: break
        H=S.Matrix.hstack(*cols)
    return H
def monomial(A,c,n):
    return (n+1)*A*c.applyfunc(lambda x:x**n)-c.applyfunc(lambda x:x**(n+1))
count=0
for groups in ([0,1,1,2,2],[0,0,0,1,1],[0,1,1,1,1],[0,0,0,0,0],[0,1,2,3,4]):
    for _ in range(20):
        s=len(groups)
        A=S.Matrix(s,s,lambda i,j:rng.randrange(-2,3) if groups[j]<=groups[i] else 0)
        c=A*S.ones(s,1); C=S.diag(*c)
        r=max(len({c[i] for i,g in enumerate(groups) if g==k and c[i]!=0}) for k in set(groups))
        H=hull(A,C,[c]); G=hull(A,C,[monomial(A,c,n) for n in range(1,r+2)])
        assert G.cols==H.cols==G.row_join(H).rank()
        count+=1
print(count,'random block hull comparisons')
@lru_cache(None)
def trees(n):
    if n==1: return ((),)
    kids=sorted((k,t) for k in range(1,n) for t in trees(k))
    def rec(rem,lo):
        if rem==0:
            yield ()
        for j in range(lo,len(kids)):
            k,t=kids[j]
            if k>rem: break
            for rest in rec(rem-k,j):
                yield (t,)+rest
    return tuple(rec(n-1,0))
@lru_cache(None)
def order(t): return 1+sum(map(order,t))
@lru_cache(None)
def factorial(t): return order(t)*S.prod(map(factorial,t))
checked=0
for r in range(1,9):
    # zero explicit donor followed by r distinct nonzero clocks
    c=S.Matrix([S.Rational(i,r) for i in range(r+1)])
    A=S.zeros(r+1)
    V=S.Matrix(r,r,lambda n,j:c[j+1]**(n+1))
    for i in range(1,r+1):
        w=V.inv()*S.Matrix([c[i]**(n+2)/S.Rational(n+2) for n in range(r)])
        for j in range(1,r+1): A[i,j]=w[j-1]
        A[i,0]=c[i]-sum(w)
    assert A*S.ones(r+1,1)==c
    assert all(monomial(A,c,n)==S.zeros(r+1,1) for n in range(1,r+1))
    assert monomial(A,c,r+1)!=S.zeros(r+1,1)
    # interpolatory output quadrature through degree r
    b=S.Matrix(r+1,r+1,lambda n,j:c[j]**n).inv()*S.Matrix([S.Rational(1,n+1) for n in range(r+1)])
    @lru_cache(None)
    def phi(t):
        v=S.ones(r+1,1)
        for u in t:
            v=v.multiply_elementwise(A*phi(u))
        return v
    for n in range(1,r+2):
        for t in trees(n):
            assert factorial(t)*b.dot(phi(t))==1
            checked+=1
print('sharp block clock counts r=1,...,8; every q1,...,qr zero, q_(r+1) nonzero')

print(checked,"exact rooted-tree order conditions on the sharp examples")
