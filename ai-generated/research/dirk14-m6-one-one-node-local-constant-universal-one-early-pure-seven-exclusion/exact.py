#!/usr/bin/env python3
"""Scalar algebra for a pure-origin insertion; all coefficients exact in Q[r,xi]."""
from fractions import Fraction as Q
def P(a=0):
    return {m:Q(v) for m,v in a.items() if v} if isinstance(a,dict) else ({(0,0):Q(a)} if a else {})
def add(a,b):
    c=dict(a)
    for m,v in b.items():c[m]=c.get(m,0)+v
    return P(c)
def scale(a,n):return P({m:v*n for m,v in a.items()})
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    c={}
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            h=(i+k,j+l);c[h]=c.get(h,0)+v*w
    return P(c)
def pw(a,k):
    ans=P(1)
    for _ in range(k):ans=mul(ans,a)
    return ans
def scalar(a,j):
    assert all(e<=1 for (_,e) in a)
    return P({(i,0):v for (i,e),v in a.items() if e==j})
r=P({(1,0):1});xi=P({(0,1):1})
phi1=scale(sub(scale(r,2),P(1)),Q(1,12))
phir=scale(mul(pw(r,3),sub(P(2),r)),Q(1,12))
assert sub(phir,phi1)==scale(mul(pw(sub(r,P(1)),3),add(r,P(1))),Q(-1,12))
print("true initial φ difference is nonzero on its ratio guards")
# m,n are prepared directly from their actual recurrences in the lambda=3 case.
m={1:P(0),2:P(0),3:P(1)}
for j in range(4,8):m[j]=scale(m[j-1],Q(j,j-3))
n={1:xi}
for j in range(1,7):n[j+1]=add(m[j],mul(r,n[j]))
delta=scale(r,Q(1,2))
left=lambda j:mul(sub(r,scale(delta,j)),n[j-1])
alpha=left(3)
K=scale(add(sub(left(4),mul(alpha,m[4])),P(1)),Q(1,4))
assert alpha==scale(mul(pw(r,2),xi),Q(-1,2))
assert K==scale(add(P(1),mul(mul(pw(r,2),sub(P(2),r)),xi)),Q(1,4))
def equation(j,factor):return scale(sub(add(mul(sub(scale(K,j),P(1)),m[j-1]),mul(alpha,m[j])),left(j)),factor)
F=equation(5,2);G=equation(6,1)
assert scalar(F,0)==add(scale(r,3),P(2))
assert scalar(G,0)==add(add(scale(pw(r,2),2),scale(r,8)),P(5))
assert scalar(F,1)==mul(pw(r,2),add(add(scale(pw(r,2),3),scale(r,-10)),P(10)))
assert scalar(G,1)==mul(pw(r,2),add(add(scale(pw(r,3),2),scale(r,-15)),P(20)))
assert sub(mul(scalar(F,1),scalar(G,0)),mul(scalar(G,1),scalar(F,0)))==scale(pw(r,2),10)
print("true ℓ=3 and nonzero first tail moment: 10(w/v)² determinant")
# Use x=w and y=v as independent parameters in the N1=0 branch.
w,v=r,xi
for l in (3,4):
    L=mul(sub(scale(v,l+3),w),add(w,scale(v,l+1)))
    R=scale(pw(v,2),(l+2)**2)
    assert sub(L,R)==scale(pw(sub(w,v),2),-1)
print("true ℓ=3,4 and zero first tail moment: −(w−v)² determinant")
