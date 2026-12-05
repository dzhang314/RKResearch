#!/usr/bin/env python3
"""Exact rank certificates for the actual finite panels, including true algebraic clock intervals."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json,os,sys
import numpy as np
import sympy as S
from scipy.linalg import qr
from heldout import R4,load5
sys.path.insert(0,str(R4))
from optima import I
def outward(x,p=280):
    n=1<<p
    a=x.l*n;b=x.h*n
    lo=F(a.numerator//a.denominator,n);hi=F(-((-b.numerator)//b.denominator),n)
    return I(lo,hi)
def det(A):
    X=[[outward(x)for x in row]for row in A];n=len(X);D=I(1)
    for k in range(n):
        j=max(range(k,n),key=lambda i:abs(X[i][k].mid()))
        if j!=k:X[j],X[k]=X[k],X[j];D=-D
        P=X[k][k];assert P.l*P.h>0
        D=outward(D*P)
        for i in range(k+1,n):
            q=outward(X[i][k]/P)
            for j in range(k+1,n):X[i][j]=outward(X[i][j]-outward(q*X[k][j]))
    assert D.l*D.h>0
    return D
def g4():
    s=json.loads((R4/'tables.json').read_text())['methods'];res=[]
    for n,r in s.items():
        if n=='classical':v=[I(x)for x in (1,F(1,4),F(-1,6),F(-1,6),F(1,4))]
        elif n=='three-eighths':v=[I(x)for x in (1,F(-1,6),F(1,9),F(-2,27),F(1,9))]
        else:
            u,w=[I(*map(F,x))for x in r['clocks']];U=(5*u-2)/2;V=(5*w-3)/3
            W=-(12*U*V+2*U-3*V+2)/15
            N=56*U*U*V+16*U*U-180*U*V*V+172*U*V+22*U+120*V*V+41*V+6
            D=4*(1-4*U)*(36*U*V-4*U-24*V+11)
            v=[I(1),U,V,W,N/D]
        res.append(v)
    return list(s),res
def main():
    names,A=g4();G=np.array([[float(x.mid())for x in row]for row in A])
    _,_,p=qr(G.T,pivoting=True,mode='economic');rows=p[:5]
    D=det([A[i]for i in rows]);print('ERK4 true algebraic signed rank5 witness rows',[names[i]for i in rows],
                                  'det enclosure',float(D.l),float(D.h))
    pairs=list(combinations_with_replacement(range(5),2));Q=[[r[i]*r[j]for i,j in pairs]for r in A]
    _,_,p=qr(np.array([[float(x.mid())for x in row]for row in Q]),pivoting=True,mode='economic');cols=p[:8]
    D=det([[row[i]for i in cols]for row in Q]);print('ERK4 true algebraic finite panel quadratic rank8 (contrast7) witness cols',[pairs[i]for i in cols],
                                  'det enclosure',float(D.l),float(D.h))
    for a in ('1/720','1/1000'):
        names,R,_,n=load5(a);M=S.Matrix([[S.Rational(x.numerator,x.denominator)for x in r]for r in R]);assert M.rank()==3
        Q=S.Matrix([[r[i]*r[j]for i,j in combinations_with_replacement(range(len(r)),2)]for r in R])
        assert Q.rank()==5
        print('ERK5',a,'exact rational rank3 signed/rank5 quadratic (contrast4)')
if __name__=='__main__':main()
