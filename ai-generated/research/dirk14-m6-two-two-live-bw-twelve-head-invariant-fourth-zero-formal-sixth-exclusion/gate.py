#!/usr/bin/env python3
"""Exact common clean-sixth transfer, including a zero fifth diagonal."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from sys import argv

mode = argv[1]
assert mode in ("fast", "direct")

S=[Q(2),Q(-1,2),Q(5,3),Q(-7,4)]
B=[Q(-3,2),Q(6),Q(8,7),Q(-9,5)]
v=S[-1]

def tabdiff(S,F):
    F=list(F)
    for k in range(1,len(S)):
        F=[(F[i+1]-F[i])/(S[i+k]-S[i]) for i in range(len(S)-k)]
    return F[0]

for n in range(6):
    F=[s**(n+1)/b for s,b in zip(S,B,strict=True)]
    top=sum(F[i]/prod(s-t for t in S if t!=s) for i,s in enumerate(S))
    if mode=="fast":
        q=sum(F[i]*prod((v-t)/(s-t) for t in S[:-1] if s!=t)
              for i,s in enumerate(S[:-1]))
    else:
        q=0
        for i in range(3):
            q+=tabdiff(S[:i+1],F[:i+1])*prod(v-s for s in S[:i])
        assert tabdiff(S,F)==top
    assert F[-1]-q==top*prod(v-s for s in S[:-1])
print("Four earlier exterior reads give the clean-sixth divided difference.")

def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r

for k in range(2,7):
    # Write l=nu/A and strip only powers of A and the fixed common tau.
    if mode=="fast":
        assert mul([k+1,-k*(k+1)],[Q(1,k+1),-1]) \
             == mul([k,-k*(k+1)],[Q(1,k),-1])
    else:
        # Both sides of the coefficient identity are quadratic in l.
        for l in (Q(-1,3),Q(0),Q(7,4)):
            left=(k+1)*(1-l*k)*(Q(1,k+1)-l)
            right=k*(1-l*(k+1))*(Q(1,k)-l)
            assert left==right==(1-l*k)*(1-l*(k+1))
print("Every undivided clean-sixth recurrence row has the earlier determinant form.")

# After the earlier zero-diagonal fifth, restrict the commutator to the
# last two inputs. All earlier inputs and advances vanish on this vector.
for v,A,c,nu,P,Qa in [
    tuple(map(Q, (1,4,5,3,2,-7))),
    (Q(-2,3),Q(5,7),Q(11,6),Q(1,8),Q(-2),Q(9)),
    (Q(1),Q(-3),Q(5),Q(0),Q(-9),Q(-1)),
]:
    if mode=="fast":
        T=lambda data: (Q(0), c*data[0]+nu*data[1])
        Z=lambda data: (v*data[0], A*data[1])
        f=(P,Qa)
        K=Z(T(f))[1]-T(Z(f))[1]-T(T(f))[1]
    else:
        # Diagonal cancels in ZT-TZ; T^2 uses its actual current advance.
        ZTminusTZ=(A-v)*c*P
        Tsq=nu*c*P+nu**2*Qa
        K=ZTminusTZ-Tsq
    assert K==(A-v-nu)*c*P-nu**2*Qa
    if not nu:
        assert K and A!=v and c and P

# At nu nonzero, the resultant in k after scaling A to 1 is l^2.
# Mode fast uses the actual linear root; mode direct independently
# computes the exact Sylvester polynomial in l coefficient by coefficient.
if mode=="fast":
    # l(k+1)=1 and 1-l*k=l at the root of 1-l(k+1).
    for l in (Q(-3),Q(1,2),Q(1),Q(7,4)):
        k=1/l-1
        assert (k+1)*(1-l*k)==1
        assert l*l*(k+1)*(1-l*k)==l*l
else:
    f=[[0,-1],[1,-1],[1]]
    r=[[0,-1],[1,-1]]
    mat=[f,r+[[0]],[[0]]+r]
    det=[Q(0)]*4
    for p in permutations(range(3)):
        parity=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        term=mul(mul(mat[0][p[0]],mat[1][p[1]]),mat[2][p[2]])
        for i,c in enumerate(term): det[i]+=(-1)**parity*c
    assert det==[0,0,1,0]
print("Zero fifth forces a nonzero sixth diagonal; its shifted root cannot match the earlier recurrence.")
