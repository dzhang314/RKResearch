#!/usr/bin/env python3
"""Exact balanced Hermite construction and independent order-weight replay."""
from functools import cache
from fractions import Fraction as F
from math import prod,factorial
import sympy as S
Q=S.Rational

def construct(p,a=Q(1,4)):
    r=(p-1)//2;s=p-1-r;assert s<=r+1
    starts=[(0,r),(a,1),(1,s)]
    C=S.zeros(p);one=S.zeros(p,1);off=0
    for x,m in starts:
        one[off]=1
        for i in range(m):C[off+i,off+i]=x
        for i in range(1,m):C[off+i,off+i-1]=1
        off+=m
    P=S.Matrix.hstack(*[C**k*one for k in range(p)])
    b=S.Matrix([[Q(1,k+1)for k in range(p)]])*P.inv()
    assert b[-1]!=0
    # independent formula for the highest tail weight
    bt=(-1)**(s-1)*Q(factorial(r)*factorial(s-1),factorial(r+s))*(Q(r+1,p)-a)/(1-a)
    assert b[-1]==bt
    rho=[b*C**(k-1)for k in range(1,s+1)]
    target=[(b-b*C**k)/k for k in range(1,s+1)]
    A=S.zeros(p)
    for j in range(r,p):
        ids=list(range(j+1,p))
        if not ids:continue
        m=len(ids)
        K=S.Matrix([[rho[k][i]for i in ids]for k in range(m)])
        vals=K.inv()*S.Matrix([target[k][j]for k in range(m)])
        for i,v in zip(ids,vals):A[i,j]=v
        assert all(sum(rho[k][i]*A[i,j] for i in ids)==target[k][j]for k in range(s))
    for j in range(r):
        Pj=P[:,j]-S.eye(p)[:,j]
        A[:,j]=P[:,j+1]/(j+1)-A*Pj
    assert all(A[i,j]==0 for i in range(p)for j in range(i,p))
    for j in range(r):assert A*P[:,j]==P[:,j+1]/(j+1)
    for k in range(1,s+1):assert b*C**(k-1)*A==(b-b*C**k)/k
    for j in range(p):assert (b*P[:,j])[0]==Q(1,j+1)
    return A,b,C,one,r,s

@cache
def n(t):return 1+sum(map(n,t))
@cache
def fac(t):return n(t)*prod(map(fac,t))
@cache
def trees(k):
    if k==1:return ((),)
    old=[t for j in range(1,k)for t in trees(j)]
    def forest(m,start):
        if not m:yield ();return
        for i in range(start,len(old)):
            t=old[i]
            if n(t)<=m:
                for f in forest(m-n(t),i):yield (t,)+f
    return tuple(forest(k-1,0))

def check_limit(A,b,r,s):
    p=A.rows
    AA=[[F(A[i,j])for j in range(p)]for i in range(p)]
    bb=list(map(F,list(b)))
    one=[F(0)]*p;one[0]=one[r]=one[r+1]=F(1)
    def blk(a,b,m):
        return [sum(a[i]*b[k-i]for i in range(k+1))for k in range(m)]
    def mult(x,y):
        return blk(x[:r],y[:r],r)+[x[r]*y[r]]+blk(x[r+1:],y[r+1:],s)
    @cache
    def av(t):
        v=phi(t)
        return [sum(AA[i][j]*v[j]for j in range(i))for i in range(p)]
    @cache
    def phi(t):
        z=one
        for ch in t:z=mult(z,av(ch))
        return z
    count=0
    for k in range(1,p+1):
        for t in trees(k):
            assert sum(a*b for a,b in zip(bb,phi(t)))==F(1,fac(t)),(p,t)
            count+=1
    return count

def check_physical(A,b,r,s,eps):
    p=A.rows;T=S.eye(p)
    off=0
    for m in (r,1,s):
        if m>1:
            for i in range(m):
                for j in range(m):T[off+i,off+j]=prod((i-k)*eps for k in range(j)) if j<=i else 0
        off+=m
    E=T*A*T.inv();w=b*T.inv()
    c=E*S.ones(p,1)
    assert list(c)==[i*eps for i in range(r)]+[Q(1,4)]+[1+i*eps for i in range(s)]
    # last output coefficient has exact pole
    assert w[-1]==b[-1]/(factorial(s-1)*eps**(s-1))
    EE=[[F(E[i,j])for j in range(p)]for i in range(p)]
    ww=list(map(F,list(w)))
    @cache
    def av(t):
        v=phi(t)
        return [sum(EE[i][j]*v[j]for j in range(i))for i in range(p)]
    @cache
    def phi(t):
        z=[F(1)]*p
        for ch in t:z=[a*b for a,b in zip(z,av(ch))]
        return z
    delta=F(0);count=0
    for k in range(1,p+1):
        for t in trees(k):
            delta=max(delta,abs(fac(t)*sum(a*b for a,b in zip(ww,phi(t)))-1))
            count+=1
    M=max(F(1),*map(abs,ww),*(abs(E)for row in EE for E in row))
    return count,delta,M

if __name__=='__main__':
    for p in range(5,21):
        A,b,C,one,r,s=construct(p)
        msg=f"p={p}, head={r}, tail={s}, pole={s-1}: B,C,D exact"
        if p<=10:
            count=check_limit(A,b,r,s)
            msg+=f"; {count} exact limit tree weights"
        print(msg,flush=True)
    for p in (7,8,9,10):
        A,b,C,one,r,s=construct(p)
        for den in (1000,100000):
            eps=Q(1,den)
            n,d,M=check_physical(A,b,r,s,eps)
            print(f"p={p}, eps=1/{den}: {n} raw tree weights evaluated, delta/eps={float(d/F(eps)):.8g}, M eps^pole={float(M*F(eps)**(s-1)):.8g}",flush=True)
