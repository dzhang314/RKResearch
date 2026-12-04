#!/usr/bin/env python3
"""Exact rational determinant divisions and finite-pair coprimality mod 103."""
from itertools import permutations
from math import factorial
from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx

p=103
names=("a","b","c","x")
Q=fmpq_mpoly_ctx.get(names)
a,b,c,x=Q.gens()
L=(x*(x-1))**8
for _ in range(8):
    L=L.derivative(3)
L/=factorial(8)
F=L.derivative(3)
beta=x*F
def at(P,u):
    return P.compose(a,b,c,u)
def divide(P,T):
    q,r=divmod(P,T)
    assert not r
    return q
def row(mask,u):
    ans=[]
    for j in range(5):
        r=Q.constant(0)
        for (i,k,l,m),v in mask.to_dict().items():
            r += Q.from_dict({(i,k,l,0):v/fmpq(j+m+1)})*u**(j+m+1)
        ans.append(r)
    return ans
signed=[]
for q in permutations(range(5)):
    parity=sum(q[i]>q[j] for i in range(5) for j in range(i+1,5))
    signed.append((-1 if parity%2 else 1,q))
def det(A):
    v=Q.constant(0)
    for sign,q in signed:
        w=Q.constant(sign)
        for i,j in enumerate(q):
            w*=A[i][j]
        v+=w
    return v

ba,bb,bc=(at(beta,u)for u in(a,b,c))
q3=x*(x-a)*(x-b)
u,v,w=[row(q3,t)for t in(a,b,c)]
rows=[row(x,a),row(x*x,a),row(x*(x-a),b),[ba*y-bb*z for z,y in zip(u,v)]]
D0=divide(det(rows+[[ba*y-bc*z for z,y in zip(u,w)]]),
          a**8*b**3*c*(a-b)**3*(a-c)*(b-c)*at(F,a))
q4=q3*(x-c)
u,v,w=[row(q4,t)for t in(a,b,c)]
D1=divide(det(rows+[[(b-a)*ba*bb*z-(c-a)*ba*bc*y+(c-b)*bb*bc*q
                     for q,y,z in zip(u,v,w)]]),
          a**8*b**4*c*(a-b)**4*(a-c)*(b-c))
assert D0.degrees()[2]==5 and D1.degrees()[2]==6
assert max(i+j for (i,j,k,l) in D0.to_dict())==17
assert max(i+j for (i,j,k,l) in D1.to_dict())==31

fa,fb,ga,gb=at(F,a),at(F,b),at(L,a),at(L,b)
U=divide((b-a)*fa*fb*L-((b-x)*ga*fb+(x-a)*gb*fa)*F,
         (b-a)*(x-a)*(x-b))
U=at(U,c)
assert U.degrees()[2]==6
lc={i+j for (i,j,k,l) in U.to_dict() if k==6}
assert max(lc)==12

M=nmod_mpoly_ctx.get(names,p)
def red(z):
    result={}
    for inds,v in z.to_dict().items():
        den=int(v.denominator)%p
        assert den
        result[inds]=int(v.numerator)%p*pow(den,-1,p)%p
    return M.from_dict(result)
u=red(U);d0=red(D0);d1=red(D1)
assert (u.degrees()[2],d0.degrees()[2],d1.degrees()[2])==(6,5,6)
E0=d0.resultant(u,"c"); E1=d1.resultant(u,"c")
assert (E0.total_degree(),E1.total_degree())==(162,258)
R1=divide(E1,red(fa)**6*red(fb)**6)
assert R1.total_degree()==174
assert E0.gcd(R1).total_degree()==0
print("Rational minor divisions and individual/joint degree bounds verified.")
print("Prime 103: preserved eliminated degrees 6, 5, 6; total resultant degrees 162 and 258.")
print("The degree-162 resultant and degree-174 saturated resultant are coprime.")
