"""Exact early quotient and physical cardinal support map for the released cubic example."""
from released_quartic import *

PARAM=["13/20","19/10","9/10","-43/40","-3/8","-13/20","-1/20"]
WP=Q("3/10")
G5=[Q(x)for x in [-1,20,-120,300,-330,132]]

def mat_vec(A,x,zero):
    return [sum((a*v for a,v in zip(row,x)),zero)for row in A]

def data():
    C=early(PARAM,WP)
    y=C['y'];gamma=C['gamma']
    ds=[prod((a-b for b in y if a!=b),start=O)for a in y]
    M=[sum((c*a**j/d for a,c,d in zip(y,gamma,ds)),Z)for j in range(6)]
    assert M[5]
    S0=[[Q(1,i+j+3)-Q(1,i+j+2)for j in range(5)]for i in range(5)]
    R=list(map(list,zip(*[gauss(S0,[Q(i==j)for j in range(5)])for i in range(5)])))
    C['mu']=M
    C['pQuin']=P([a*b for a,b in zip(G5,M)])
    C['W_polys']=[P([a*b for a,b in zip(row,M[:5])])for row in R]
    # Exact moment mismatch for j=5 is proportional to the original scale quintic.
    assert sum((p*(Q(1,j+8)-Q(1,j+7))for j,p in enumerate(C['W_polys'])),P())-P([0]*5+[M[5]])==-C['pQuin']/G5[5]
    return C
