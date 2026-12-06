#!/usr/bin/env python3
"""Exact finite replay of the relative-stability-derivative identities."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
from math import prod

def replay(p):
    # Signed non-adjacent entries, some zero. Consecutive chain and last weight nonzero.
    A=[[Q(0) for _ in range(p)]for i in range(p)]
    for i in range(p):
        for j in range(i):
            A[i][j]=Q(((-1)**(i+j))*(1+i+j),1+i-j) if i==j+1 else Q((3*i-7*j)%11-5,1+i+j)
    b=[Q((2*i+1)*(-1)**i,i+2)for i in range(p)]
    R=defaultdict(Q);D=defaultdict(Q);DD=defaultdict(Q);W=Q(0)
    def edge(i,j):return ('a',i,j)
    def weight(i):return ('b',i)
    def pair(e,f):return tuple(sorted((e,f)))
    for n in range(1,p+1):
        for s in combinations(range(p),n):
            es=[edge(i,j)for j,i in zip(s,s[1:])]+[weight(s[-1])]
            value=b[s[-1]]*prod(A[i][j]for j,i in zip(s,s[1:]))
            R[n]+=value;W+=abs(value)
            for e in es:D[e,n]+=value
            for e,f in combinations(es,2):DD[pair(e,f),n]+=value
    H1=max(Q(1),*map(abs,D.values()));H2=max(H1,*map(abs,DD.values()))
    assert H2<=max(Q(1),W)
    # Independent forward/backward recurrences and first derivative factorization.
    P=[[Q(0)]*p for i in range(p)];B=[[Q(0)]*p for i in range(p)]
    for i in range(p):P[i][0]=Q(1);B[i][0]=b[i]
    for n in range(1,p):
        for i in range(p):
            P[i][n]=sum((A[i][j]*P[j][n-1]for j in range(i)),Q(0))
            B[i][n]=sum((A[j][i]*B[j][n-1]for j in range(i+1,p)),Q(0))
    kappa=R[p]
    assert kappa
    alpha=[prod(A[v+1][v]for v in range(i))for i in range(p)]
    beta=[b[-1]*prod(A[v+1][v]for v in range(i,p-1))for i in range(p)]
    assert all(alpha[i]*beta[i]==kappa for i in range(p))
    assert all(P[i][i]==alpha[i] and B[i][p-i-1]==beta[i]for i in range(p))
    for i in range(p):
        assert all(D[weight(i),n]==b[i]*P[i][n-1]for n in range(1,p+1))
        for j in range(i):
            for n in range(2,p+1):
                cv=sum((B[i][r]*P[j][n-2-r]for r in range(n-1)),Q(0))
                assert D[edge(i,j),n]==A[i][j]*cv
            assert D[edge(i,j),2]==b[i]*A[i][j]
            for k in range(j+1,i):
                assert DD[pair(edge(i,k),edge(k,j)),3]==b[i]*A[i][k]*A[k][j]
                # Telescoping normalized factorization of the two-edge path.
                z=(kappa*b[i]/beta[i])*(A[i][k]*alpha[k]/alpha[i])*(A[k][j]*alpha[j]/alpha[k])/alpha[j]
                assert z==b[i]*A[i][k]*A[k][j]
    for j in range(p-3):
        assert DD[pair(edge(j+1,j),edge(j+3,j+2)),4]==b[j+3]*A[j+3][j+2]*A[j+2][j+1]*A[j+1][j]
    print(f'p={p}: all first derivative factors, one/two-edge and consecutive three-edge extractions verified; H1<=H2<=W.')

for p in range(5,13):replay(p)
