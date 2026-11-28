#!/usr/bin/env python3
"""Pure rear-star quotient: all three fit discriminants are affine in s."""
from arithmetic_fast import *
from other_arithmetic_pitch import make as front
def shift(P,c):
    A=[]
    for k in reversed(P):A=add(mul(A,[c,Rat(1)]),[k])
    return A
def centered():
    C0=h-1;W,_T,_F=front();F=shift(_F,C0);T=shift(_T,C0)
    R=[Rat(1),Z,Rat(-1)/2]
    K=shift(L4,C0);assert not (K[4]-1)
    z0,z1,z2,z3=K[:4];a0=2*l4(b)-z0-z1
    P0=[z0,z1,a0];P1=[z2-a0,z3,Rat(1)]
    columns=(F,scal(T,-1),R)
    delta=det(*columns)
    adj=[tuple(det(*(columns[:i]+(P,)+columns[i+1:])) for P in (P0,P1)) for i in range(3)]
    core=(delta,tuple(adj),T,R,F,P0,P1)
    return core
if __name__=='__main__':
    D,adj,T,R,F,P0,P1=centered()
    for k,P in [('Delta',D),*( (f'C{i}{j}',r) for i,A in enumerate(adj) for j,r in enumerate(A))]:
        print(k,'shape',deg(P.n),'den',deg(P.d),'factors',[(deg(f),e) for f,e in P.n.factor()[1]],flush=True)
