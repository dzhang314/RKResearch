#!/usr/bin/env python3
"""Exact comparison-space dimension and invariant panel whitening identities."""
from pathlib import Path
import sys,os,itertools,json
from fractions import Fraction as F
import sympy as S
import numpy as np
B=Path(__file__).resolve().parent
sys.path.insert(0,os.environ.get('RK_RELATIVE_OPTIMA',str(B.parent/'erk4-lexminimax')))
from exact_norms import U,V,W,Q,D,N
def exact_dimension():
    g=[S.Integer(1),U,V,W,Q]
    labels=list(itertools.combinations_with_replacement(range(5),2))
    pol=[S.Poly(S.cancel(g[i]*g[j]*D*D),U,V)for i,j in labels]
    mons=sorted(set().union(*(set(p.monoms())for p in pol)))
    M=S.Matrix([[p.coeff_monomial(x)for p in pol]for x in mons])
    assert M.rank()==14
    z=[S.Rational(0)]*len(labels)
    for ij,a in [((0,0),S.Rational(1,6)),((0,1),S.Rational(1,6)),((0,2),-S.Rational(1,4)),((0,3),S.Rational(5,4)),((1,2),1)]:z[labels.index(ij)]=a
    assert M*S.Matrix(z)==S.zeros(len(mons),1)
    # The nine grade-five residuals are an injective linear image of g.
    M0=S.Matrix([[-1,0,0,0,0],[S.Rational(1,4),0,0,0,0],[0,1,0,0,0],[0,-S.Rational(1,4),0,0,0],
                 [0,0,1,0,0],[0,0,-S.Rational(1,4),0,0],[0,0,0,1,0],[0,0,0,-S.Rational(1,4),0],[0,0,0,0,1]])
    assert M0.rank()==5
    print('ERK4 family signed span 5; squared loss monomial matrix shape',M.shape,'rank',M.rank(),'comparison dimension modulo constants 13.')
    print('sole exact relation',[(ij,str(a))for ij,a in zip(labels,z)if a])
    # Rank witness: use 14 columns excluding UV by relation, find 14
    # independent row monomials by exact row-space pivot. This makes the
    # rank check independently reproducible without giant determinants.
    sel=[j for j,x in enumerate(labels)if x!=(1,2)];assert M[:,sel].rank()==14
    rows=list((M[:,sel].T).rref()[1]);assert len(rows)==14
    minor=S.factor(M.extract(rows,sel).det());assert minor!=0
    print('14x14 exact minor at row monomials',[mons[i]for i in rows], 'det',str(minor))
def leverage(R,rank,centered=False):
    X=np.asarray(R,float);X=X-X.mean(axis=0) if centered else X
    u,s,vt=np.linalg.svd(X,full_matrices=False)
    assert s[rank-1]>1e-10*s[0] and (rank==len(s) or s[rank]<1e-10*s[0])
    out=len(X)*np.sum(u[:,:rank]**2,axis=1)
    assert abs(out.sum()-len(X)*rank)<1e-9
    return out
def invariant_control():
    # Exact rational proof replay of normalization under full coordinate
    # changes, plus maximum attained by rank-one form.
    R=S.Matrix([[1,S.Rational(1,3),0],[1,-1,2],[1,0,1],[1,2,-1]])
    k=R.rows;C=R.T*R/k;assert C.det()>0
    T=S.Matrix([[2,1,3],[0,1,1],[1,-1,1]]);assert T.det()!=0
    Z=S.Matrix([[1,-2,3],[2,0,1]]);G=Z.T*Z
    R1=R*T.T;C1=T*C*T.T;G1=T.inv().T*G*T.inv()
    assert S.trace(G*C)==S.trace(G1*C1)
    for j in range(k):
        x=R[j,:].T;y=T*x
        e=(x.T*G*x)[0]/S.trace(G*C)
        assert e==(y.T*G1*y)[0]/S.trace(G1*C1)
        l=(x.T*C.inv()*x)[0]
        assert l==(y.T*C1.inv()*y)[0]
        z=C.inv()*x;B0=z*z.T
        assert (x.T*B0*x)[0]/S.trace(B0*C)==l
    print('Exact nonorthogonal-coordinate invariance and rank-one sharpness verified.')
if __name__=='__main__':exact_dimension();invariant_control()
