"""Exact checks of the three-tall-gap sparse-row inequality."""
from fractions import Fraction as F
from math import comb, prod
from random import Random
from check_tall_cancellation import tall_gap
from check_signed_row_sparsity import roots, moment, norm

def matvec(A,v):return [sum(x*y for x,y in zip(row,v)) for row in A]
def abs_table(A,b):return [[abs(x) for x in row] for row in A],list(map(abs,b))
def linear(A,b,r):
    c=list(map(sum,A));v=matvec(A,[x**r for x in c])
    return sum(w*(a-x**(r+1)/(r+1)) for w,a,x in zip(b,v,c))
def square(A,b,r):
    c=list(map(sum,A));v=matvec(A,[x**r for x in c])
    return sum(w*(a-x**(r+1)/(r+1))**2 for w,a,x in zip(b,v,c))
def bound(d,M,r):
    return (1+F(1,(r+1)**2))*d[0]+(2+F(2,r+1))*d[1]/M+2*r*d[2]/M**2
def check(A,b,k,eps,exact=False):
    m=2*k+eps;H=2**m-1;mu=norm(k,eps)
    B,w=abs_table(A,b);c=list(map(sum,B));M=max(F(1),*c);d=tall_gap(A,b,3)
    e=[square(A,b,r) for r in range(1,m+1)]
    f=[square(B,w,r) for r in range(1,m+1)]
    for r,(x,y) in enumerate(zip(e,f),1):
        assert y>=0 and y-x<=M**(2*r+2)*bound(d,M,r)
        if exact:assert x==0
        assert abs(linear(B,w,r)-linear(A,b,r))<=M**(r+1)*(d[0]+d[1]/M+r*d[2]/M**2)
        if exact:assert linear(A,b,r)==0
    S=[i for i,row in enumerate(B) if sum(v!=0 for j,v in enumerate(row) if j!=i or not eps)<=k]
    for i in S:
        rr=[c[j] for j,v in enumerate(B[i]) if v and (j!=i or not eps)]
        rr += [F(0)]*(k-len(rr))
        P=roots(rr+rr+([c[i]] if eps else []))
        assert sum(a*sum(v*x**r for r,v in enumerate(P)) for a,x in zip(B[i],c))==0
        I=(-1)**eps*moment(P,c[i])
        assert I>=mu*c[i]**(m+1)
        ei=[z-c[i]**(r+1)/(r+1) for r,z in enumerate(sum(a*x**r for a,x in zip(B[i],c)) for r in range(m+1))]
        assert ei[0]==0 and (-1)**eps*I+sum(x*y for x,y in zip(P,ei))==0
        assert I**2<=M**(2*m+2)*H*sum(comb(m,r)*ei[r]**2/M**(2*r+2) for r in range(1,m+1))
    lhs=sum(w[i]*c[i]**(2*m+2) for i in S)
    rhs=M**(2*m+2)*H/mu**2*sum(comb(m,r)*(e[r-1]/M**(2*r+2)+bound(d,M,r)) for r in range(1,m+1))
    assert lhs<=rhs
    if exact:
        assert sum(x*y**(2*m+2) for x,y in zip(b,map(sum,A)))==F(1,2*m+3)
        assert sum(wi*ci**(2*m+2) for wi,ci in zip(w,c))>=F(1,2*m+3)
    return len(S),m

def euler(p):
    s=p*(p+1)//2;A=[[F(0)]*s for _ in range(s)];b=[];offset=0
    for n in range(1,p+1):
        w=prod(F(n,n-j) for j in range(1,p+1) if j!=n)
        for i in range(n):
            for j in range(i):A[offset+i][offset+j]=F(1,n)
            b.append(w/n)
        offset+=n
    return A,b

def main():
    rng=Random(1729);rows=squares=0
    for eps in (0,1):
        for k in range(1,5):
            for _ in range(16):
                s=8
                A=[[F(rng.randrange(-6,7),7) if (j<i or eps and j==i) and rng.randrange(3) else F(0)
                    for j in range(s)] for i in range(s)]
                b=[F(rng.randrange(-6,7),7) for _ in range(s)]
                n,m=check(A,b,k,eps);rows+=n;squares+=m
    print(rows,'signed sparse-row checks;',squares,'signed square-gap checks')
    for p in range(7,14,2):
        A,b=euler(p)
        for k in range(1,(p-3)//4+1):
            check(A,b,k,0,True)
    print('Exact Euler extrapolation moment/square controls passed for orders 7,9,11,13')
if __name__=='__main__':main()
