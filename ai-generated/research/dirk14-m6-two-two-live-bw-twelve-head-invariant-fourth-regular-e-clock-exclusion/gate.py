#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations,product
import sys
direct=sys.argv[1]=='direct'

def det(m):
    ans=Q(0)
    for p in permutations(range(len(m))):
        d=Q((-1)**sum(p[j]>p[k] for k in range(len(p)) for j in range(k)))
        for k,j in enumerate(p):d*=m[k][j]
        ans+=d
    return ans

checks=0
for y,u,v in permutations(map(Q,(-2,1,4,Q(5,3))),3):
    for w,s in product(map(Q,(0,2,-3)),map(Q,(0,1,-2))):
        mat=[[Q(1),Q(1),Q(1)],[y,u,v],[Q(0),w*(u-y),s]]
        if direct: d=det(mat)
        else: d=(u-y)*(s-w*(v-y))
        assert d==(u-y)*(s-w*(v-y))
        if d:
            # Eliminate a,b or use a Cramer column replacement on an exact signed control.
            z=(Q(2),Q(-1),Q(6)); rhs=[sum(a*b for a,b in zip(r,z)) for r in mat]
            if direct:
                zz=[]
                for j in range(3):
                    large=[r[:] for r in mat]
                    for i in range(3):large[i][j]=rhs[i]
                    zz.append(det(large)/d)
            else:
                C=(rhs[2]-w*(rhs[1]-y*rhs[0]))/(s-w*(v-y))
                B=(rhs[1]-y*rhs[0]-(v-y)*C)/(u-y)
                zz=[rhs[0]-B-C,B,C]
            assert tuple(zz)==z
        assert det([[Q(1),Q(1)],[y,u]])==u-y
        checks+=1
print(f'Pure U two-source and three-source tap matrices: {checks} exact signed controls, including vanishing-coefficient borders.')

def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def K(T,z,x):
    V=mv(T,x)
    return [zj*t-r-s for zj,t,r,s in zip(z,V,mv(T,[a*b for a,b in zip(z,x)]),mv(T,V))]

# First two exterior primitive inputs are zero, p3 starts at third, p4 at fourth.
# The pure final row has had both/three possible causal taps killed by the matrices above.
for late in (False,True):
    n=6 if late else 5
    X=[Q(0),Q(-2),Q(3),Q(4),Q(8),Q(3)][:n]  # last is the same carrier label if desired
    if not late:X[-1]=Q(-2)
    T=[[Q((i+3)*(j+2)%11-5,13) if j<=i else Q(0) for j in range(n)] for i in range(n)]
    for j in range(2,n-1):T[-1][j]=0
    P=[Q(0),Q(0),Q(0),Q(7),Q(-3),Q(0)][:n];P[-1]=0
    if direct:val=K(T,X,P)[-1]
    else:
        a=mv(T,P)
        structural=[j for j in range(n) if P[j] or a[j]]
        assert all(j in range(3,n-1) for j in structural)
        val=X[-1]*a[-1]-sum(T[-1][j]*(X[j]*P[j]+a[j]) for j in structural)
    assert val==0
print('Pure U fourth-commutator value at the literal next tested return is zero after the causal tap cuts.')
