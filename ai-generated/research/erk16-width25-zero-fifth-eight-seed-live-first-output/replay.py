#!/usr/bin/env python3
from itertools import permutations
from flint import fmpq, fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

p=103
X=fmpq_poly([0,1])
def jac(n):
    T=(X*(1-X))**(n+1)
    for _ in range(n):T=T.derivative()
    H,r=divmod(T,X*(1-X))
    assert r.is_zero()
    H/=H[n]
    assert all(((X*(1-X))*X**j*H).integral()(1)==0 for j in range(n))
    return H

def determinant(M,zero):
    if len(M)==1:return M[0][0]
    return sum(((-1)**j*c*determinant([row[:j]+row[j+1:] for row in M[1:]],zero)
                for j,c in enumerate(M[0]) if c!=0),zero)

J=jac(7)
D=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in J],p)
assert D.gcd(D.derivative()).is_one() and D(0)!=0 and D(1)!=0
F=fq_default_ctx(p,4,'w')
K=fq_default_poly_ctx(F); x=K.gen()
roots=[a for a,m in K([int(c) for c in D]).roots()]
assert len(roots)==7 and len(set(roots))==7

def lift(f):
    return K([F(int(c.numerator))/F(int(c.denominator)) for c in f])

I0=(X*(1-X)*jac(3)).integral()
assert I0==-(X**2*(X-1)**2*(14*X*X-14*X+3))/84
H=determinant([[fmpq(1,j+k+3)-X*fmpq(1,j+k+2) for k in range(4)] for j in range(3)]+[
    [-X**(k+3)*fmpq(1,(k+2)*(k+3)) for k in range(4)]],fmpq_poly())
assert H==(X**3*(X-1)**2*(98*X**4-224*X**3+189*X*X-70*X+10))/127008000
I0,H=map(lift,(I0,H))
count=0
for a,u in permutations(roots,2):
    r=a/u
    assert I0(r)!=0 and H(r)!=0
    count+=1
assert count==42
print('42 distinct fixed-grid ratios: both zero- and one-provider gates nonzero')

def primitive(f):
    return K([F(0)]+[c*F(pow(j+1,-1,p)) for j,c in enumerate(f)])

def replace_column(M,c,v):
    return [row[:c]+[v[i]]+row[c+1:] for i,row in enumerate(M)]

count=0
for u in roots:
    for a,b in permutations(roots,2):
        r,s=a/u,b/u
        W=x*(x-r)*(x-s)
        G=[[primitive(W*x**(i+j))(1) for j in range(3)] for i in range(3)]
        det=determinant(G,F(0))
        assert det!=0
        Q=[]
        for t in (r,s):
            right=[primitive(W*x**j)(t) for j in range(3)]
            Q.append(K([determinant(replace_column(G,k,right),F(0))/det for k in range(3)]))
        test=x*(x-r)
        values=[primitive(q*test)(1)-primitive(test)(t) for q,t in zip(Q,(r,s))]
        assert values[0]*Q[1](s)-values[1]*Q[0](s)!=0
        count+=1
assert count==294
print('294 two-provider geometric triples: unit Gram and nonzero tap consistency determinant')
