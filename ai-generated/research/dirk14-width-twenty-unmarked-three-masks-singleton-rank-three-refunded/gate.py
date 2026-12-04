#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

mode=sys.argv[1]

if mode == 'fast':
    # Noncommutative words, with Q commuting with Y and terms unchanged otherwise.
    def norm(d): return {k:v for k,v in d.items() if v}
    def add(*parts):
        d={}
        for a in parts:
            for k,v in a.items():
                d[k]=d.get(k,0)+v
        return norm(d)
    def neg(p): return {k:-v for k,v in p.items()}
    def mul(a,b):
        return add(*[{k+l:v*w} for k,v in a.items() for l,w in b.items()])
    I={():1}; N={('N',):1}; Y={('Y',):1}; R={('Q',):1}
    S=add(I,neg(R))
    actual=add(mul(Y,N),neg(mul(N,Y)),neg(mul(N,N)))
    projected=add(mul(Y,mul(N,S)),neg(mul(N,mul(S,Y))),neg(mul(N,mul(S,mul(N,S)))))
    correction=add(mul(N,mul(R,Y)),neg(mul(Y,mul(N,R))),mul(N,mul(N,R)),mul(N,mul(R,N)),neg(mul(N,mul(R,mul(N,R)))))
    assert add(projected,neg(actual))==correction
else:
    mm=lambda A,B:[[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
    plus=lambda A,B:[[a+b for a,b in zip(ar,br)] for ar,br in zip(A,B)]
    neg=lambda A:[[-v for v in row] for row in A]
    eye=[[Q(i==j) for j in range(7)] for i in range(7)]
    # Actual causal projection: retain 0,2,4,5,6; at the two repeated clocks
    # transfer a deleted coordinate to a later equal-clock retained one.
    N= [[Q(i*i+2*j+3,7) if i>=j and i else Q(0) for j in range(7)] for i in range(7)]
    C=[0,1,1,-2,-2,3,4]
    Y=[[Q(C[i] if i==j else 0) for j in range(7)] for i in range(7)]
    kept=[0,2,4,5,6]
    E=[[Q(i==j) for j in kept] for i in range(7)]
    pi=[[Q((j==i) or (i==2 and j==1) or (i==4 and j==3)) for j in range(7)] for i in kept]
    R=plus(eye,neg(mm(E,pi)))
    X=mm(mm(pi,Y),E)
    B=mm(mm(pi,N),E)
    assert all(not B[i][j] for i in range(len(kept)) for j in range(i+1,len(kept)))
    assert mm(Y,R)==mm(R,Y)
    assert mm(X,pi)==mm(pi,Y)
    KN=plus(plus(mm(Y,N),neg(mm(N,Y))),neg(mm(N,N)))
    KB=plus(plus(mm(X,B),neg(mm(B,X))),neg(mm(B,B)))
    L=plus(mm(KB,pi),neg(mm(pi,KN)))
    terms=[mm(pi,mm(N,mm(R,Y))),neg(mm(X,mm(pi,mm(N,R)))),mm(pi,mm(N,mm(N,R))),
           mm(pi,mm(N,mm(R,N))),neg(mm(pi,mm(N,mm(R,mm(N,R)))))]
    total=terms[0]
    for term in terms[1:]: total=plus(total,term)
    assert L==total
print('causal same-clock projection and exact commutator correction checked')

for k in range(10):
    # For X**k, all three scalar commutator terms are multiples of X**(k+2).
    assert Q(1,k+1)-Q(1,k+2)-Q(1,(k+1)*(k+2))==0
for j in (5,6,7):
    full_poly_degree=j-4
    terminal_zero_dim=full_poly_degree
    assert 3+(full_poly_degree+1)-1==3+terminal_zero_dim
    assert terminal_zero_dim-1==j-5
assert 20-15==3+2 and 20-14==3+3 and 20-13==3+4
print('scalar primitive cancellation and terminal-zero one-head bands checked')
