#!/usr/bin/env python3
"""Determinantal affine h gate for the singular arithmetic high curve."""
from arithmetic_distinct_axis_core import *
from arithmetic_distinct_axis_equal_width import project
from time import monotonic

def by_h(z):
    R=[{} for _ in range(deg(z)[0]+1)]
    for (i,j,k),v in z.to_dict().items():R[i][0,j,k]=v
    return list(map(C0.from_dict,R))
def bareiss(M):
    n=len(M);M=[row.copy() for row in M];factor=C0.constant(1);sign=1
    for i in range(n-1):
        k=next((j for j in range(i,n) if M[j][i]),None)
        if k is None:return C0.constant(0)
        if k!=i:M[i],M[k]=M[k],M[i];sign=-sign
        a=M[i][i]
        for j in range(i+1,n):
            t=M[j][i]
            for k in range(i+1,n):
                x=a*M[j][k]-t*M[i][k]
                y,r=divmod(x,factor)
                assert not r
                M[j][k]=y
        factor=a
    return sign*M[-1][-1]
def build_line(U,V):
    cf=[by_h(t) for t in (U,V)]
    assert list(map(len,cf))==[7,7]
    z=C0.constant(0)
    M=[[p[k-j] if 0<=k-j<len(p) else z for p in cf for j in range(5)] for k in range(11)]
    ta=monotonic();R0=bareiss([M[0],*M[2:]])
    print('first h line coefficient shape/time',deg(R0),monotonic()-ta,flush=True)
    tb=monotonic();R1=bareiss([M[1],*M[2:]])
    print('second h line coefficient shape/time',deg(R1),monotonic()-tb,flush=True)
    return R0,R1
def normalized_line(U,V,W):
    H,p,q=C0.gens()
    A,B=build_line(U,V)
    assert deg(A)==deg(B)==(0,50,49)
    g=A.gcd(B)
    assert g/g.leading_coefficient()==(p-q-1)**3
    X,x=divmod(A,g);Y,y=divmod(B,g);assert not x and not y
    assert deg(X)==deg(Y)==(0,47,46)
    assert X.gcd(W).is_constant() and Y.gcd(W).is_constant()
    return X,Y

if __name__=='__main__':
    U,V=fold();_,_,I,gs,W=project()
    A,B=normalized_line(U,V,W)
    assert [(deg(w),k) for w,k in B.factor()[1]]==[((0,47,46),1)]
    print('normalized h-line (A,B) bidegrees',deg(A)[1:],deg(B)[1:],
          'slope branch B=0 retained separately',flush=True)
