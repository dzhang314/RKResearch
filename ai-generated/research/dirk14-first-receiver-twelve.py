"""Index, transfer and formal-polynomial checks for DIRK14-FIRST-RECEIVER-BOUND.md.
The lower-bound proof is written; this script is not an order-fourteen search or a Lean certificate.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

def det(matrix):
    rows=list(map(list,matrix)); val=F(1)
    for i,row in enumerate(rows):
        pivot=next((k for k in range(i,len(rows)) if rows[k][i]),None)
        if pivot is None:return F(0)
        if pivot!=i:rows[i],rows[pivot]=rows[pivot],rows[i];val=-val
        lead=rows[i][i];val*=lead
        for k in range(i+1,len(rows)):
            t=F(rows[k][i],lead)
            rows[k]=[a-t*b for a,b in zip(rows[k],rows[i])]
    return val

def advance(p, primitive):
    return [F(0)]+[F(a,k+1) if primitive else F(a) for k,a in enumerate(p)]
def J(p):return advance(p,True)
def X(p):return advance(p,False)
def test(p):return [sum(p),sum(J(p)),sum(J(J(p)))]
assert det([test([0]*k+[1]) for k in (1,2,3)])!=0
P=[0,-1,6,-10,5];assert test(P)==[0,0,0]
cols=[P,X(P),J(P),X(X(P)),X(J(P))]
assert det([(p+[0]*6)[1:6] for p in cols])==F(-1,4)
for labels in [(0,1),(1,2,-1),(-3,F(3,2),4,1)]:
    m=2*len(labels)
    M=[[x**k for k in range(m)] for x in labels]+[[0]+[k*x**(k-1) for k in range(1,m)] for x in labels]
    assert det(M)
# Two integral transfers through the exact paid grades.
for g in range(7):
    for q in range(8):
        assert g+q<=13
        # integral_0^1 (J x^g)(x^q)' = integral_0^1 x^g (1-x^q).
        assert F(q,(g+1)*(g+q+1))==F(1,g+1)-F(1,g+q+1)
# Each possible receiver and dead row, including j=1 and j=13.
for h in (13,14):
    for j in range(1,h):
        A=[[F(i*23+k+2,3) if 1<=k<=i and (k!=j or i in [j,h,16,19]) else F(0)
            for k in range(21)] for i in range(21)]
        U=[F(i==j) if i<=h else F(i-2,19) for i in range(21)]
        e=[F(k==j) for k in range(21)]
        w=[U[k]-e[k] for k in range(21)]
        z=[A[k][j]-A[j][j]*e[k] for k in range(21)]
        V=[sum(A[k][l]*U[l] for l in range(21))-A[j][j]*e[k] for k in range(21)]
        Aw=[sum(A[k][l]*w[l] for l in range(21)) for k in range(21)]
        assert V==[a+b for a,b in zip(Aw,z)]
        assert next(k for k,x in enumerate(z) if x)==h
        assert next(k for k,x in enumerate(V) if x)==h and V[h]==z[h]!=0
        assert all(w[i]==Aw[i]==0 for i in range(h+1))
        for t in range(1,13):
            if t!=j:assert A[t][j]==0
        # The receiver itself may participate in the row edit.
        r=[F(k==h) for k in range(21)]
        M=[[A[i][k]+A[i][j]*(r[k]-e[k]) for k in range(21)] for i in range(21)]
        assert all(sum(X)==sum(Y) and X[j]==0 for X,Y in zip(M,A))
        assert all(not M[i][k] for i in range(1,21) if i!=j for k in range(i+1,21))
        assert M[h][h]!=A[h][h] and M[j][h]!=0
# Every possible size of child and pair of incomparable bottommost marks.
for n in range(1,15):
    for u in range(1,n):
        assert u-1<=6 or n-u<=6
        assert u-1<=5 or u>=7
        assert all(u<=7 or v<=7 for v in range(1,n-u))
# Strict rank growth up to fullness on the last eight sites.
ranks=[(r4,r5,r6) for r4,r5,r6 in product(range(9),repeat=3) if 5<r4<r5<r6<=8 and r5<8]
assert ranks==[(6,7,8)]
print('pass: formal T3 and T4, T6 minor -1/4, Hermite samples, 56 transfer pairs, both receiver indices x all 25 dead rows, grade and rank budgets')
