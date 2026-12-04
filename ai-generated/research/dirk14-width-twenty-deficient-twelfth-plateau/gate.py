#!/usr/bin/env python3
"""Exact compact-section controls and plateau rank/grade decisions."""
from fractions import Fraction as Q
from itertools import product
import sys

mode = sys.argv[1]
c = [Q(0), Q(2,3), Q(0), Q(2,3), Q(1,4), Q(2,3)]
keep = [0,1,3,4]
S = [[1,0,0,0],[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1],[0,2,-1,0]]
B = [[0,0,0,0],[Q(1,6),Q(1,2),0,0],[Q(1,5),Q(1,3),Q(2,15),0],
     [Q(1,8),-Q(1,12),Q(3,16),Q(1,48)]]
b = [Q(2,7),-Q(1,3),Q(4,9),Q(3,7),Q(8,9),-Q(2,5)]
orders = list(range(1,7))

if mode == "fast":
    def tr(M): return list(map(list,zip(*M)))
    def mm(M,N): return [[sum(x*y for x,y in zip(m,z)) for z in tr(N)] for m in M]
    P = [[int(i==j) for j in range(6)] for i in keep]
    EP = mm(S,P)
    A0 = mm(mm(S,B),P)
    A = [[A0[i][j] + (i+1)*(int(i==j)-EP[i][j]) for j in range(6)] for i in range(6)]
    assert mm(P,S) == [[int(i==j) for j in range(4)] for i in range(4)]
    assert mm(A,S) == mm(S,B)
    assert all(not A[i][j] for i in range(6) for j in range(i+1,6))
    assert list(map(sum,A)) == c
    assert all(not S[i][j] or c[i]==c[k] for i in range(6) for j,k in enumerate(keep))
    bp = [z[0] for z in mm(tr(S),[[x] for x in b])]
    yp = [1-c[i] for i in keep]
    y = [1-x for x in c]
    for j in orders:
        dy = [[b[i]*y[i]**(j-1)] for i in range(6)]
        dp = [[bp[i]*yp[i]**(j-1)] for i in range(4)]
        D = [[v[0]-b[i]*y[i]**j/j] for i,v in enumerate(mm(tr(A), dy))]
        Dp = [[v[0]-bp[i]*yp[i]**j/j] for i,v in enumerate(mm(tr(B),dp))]
        assert mm(tr(S),D)==Dp
    for k in range(14):
        assert sum(b[i]*c[i]**k for i in range(6))==sum(bp[j]*c[i]**k for j,i in enumerate(keep))
    v = mm(S,[[5],[1],[3],[2]])
    w = mm(S,[[1],[2],[-1],[4]])
    z = [[a[0]*bb[0]] for a,bb in zip(v,w)]
    assert mm(EP,z)!=z
    allowed = [(e,m) for e,m in product((14,15),(18,19)) if m-e>=5]
    rows={}
    for ds in product(range(1,3),repeat=4):
        if sum(ds)!=5: continue
        d=ds.index(2)
        steps={8:ds[0]==1,9:ds[0]==ds[1]==1,10:ds[1]==ds[2]==1}
        rows[d+7]=tuple(j for j in (3,4,5) if not steps[13-j])
elif mode == "direct":
    import sympy as sp
    S,B,b,c=map(sp.Matrix,(S,B,b,c))
    P=sp.eye(6)[keep,:]
    K=sp.eye(6)-S*P
    A=S*B*P+sp.diag(*range(1,7))*K
    c1=P*c
    C=sp.diag(*c); C1=sp.diag(*c1)
    assert K*S==sp.zeros(6,4) and B==P*A*S and K*A*S==sp.zeros(6,4)
    assert A.is_lower and A*sp.ones(6,1)==c and P*S==sp.eye(4)
    assert C*S==S*C1
    bp=S.T*b
    G=lambda B,Bb,Y,k: (B.T*Y**(k-1) - Y**k/k)*Bb
    for k in orders:
        assert G(B,bp,sp.eye(4)-C1,k)==S.T*G(A,b,sp.eye(6)-C,k)
    for k in range(14):
        assert b.T*C**k*sp.ones(6,1)==bp.T*C1**k*sp.ones(4,1)
    v,w=S*sp.Matrix([5,1,3,2]),S*sp.Matrix([1,2,-1,4])
    assert K*sp.matrix_multiply_elementwise(v,w)!=sp.zeros(6,1)
    allowed=[]
    for m in range(18,20):
        for e in range(14,16):
            for omitted in range(m):
                assert (m-omitted)-(e-min(omitted,e)) <= m-e
            if m>=e+5: allowed.append((e,m))
    rows={}
    for double in range(7,11):
        chain=[14]
        for step in range(7,11): chain.append(chain[-1]+1+int(step==double))
        assert chain[-1]==19
        forcelocal={8} if chain[1]==15 else set()
        for h in (9,10):
            if chain[h-7]-chain[h-8]==1 and chain[h-8]-chain[h-9]==1:
                forcelocal.add(h)
        rows[double]=tuple(13-h for h in (10,9,8) if h not in forcelocal)
else:
    raise AssertionError(mode)

assert allowed==[(14,19)]
assert rows=={7:(4,5),8:(3,4),9:(3,),10:()}
print("Causal exact same-clock controls: 2 eliminated rows, 6 descended adjoints, 14 scalar moments; not multiplicative.")
print("Deficient plateau after compact cubic ingress: e7=14, e11=e12=19.")
for k, v in sorted(rows.items()):
    print(f"Double at {k}->{k+1}: complementary lower grades {list(v)}.")
