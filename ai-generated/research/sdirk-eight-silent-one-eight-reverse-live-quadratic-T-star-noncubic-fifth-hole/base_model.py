"""Exact Q(t,u)[g,r,X] coordinates, t^2=1/2 and fixed silent eighth gap."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx, fmpq_mat
from functools import lru_cache
from time import monotonic

C=fmpq_mpoly_ctx.get(('t','u','gamma','r','s'),ordering='lex')
t,u,g,r,s=C.gens(); one=C.constant(1); zero=C.constant(0)
L3=(-Q(1,20),Q(3,5),-Q(3,2),1)
L4=(Q(1,70),-Q(2,7),Q(9,7),-2,1)
TM=t*t-Q(1,2); UM=u**3-4*u*u-u+2
def red(A):
    return (A%TM)%UM if not isinstance(A,(int,Q)) else C.constant(A)
def ev(co,X):
    p=zero
    for a in reversed(co):p=p*X+a
    return red(p)
def coeff(A,i,j):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in A.to_dict().items() if e[i]==j})
def at(A,i,X):
    y=zero
    for j in range(A.degrees()[i],-1,-1):y=red(y*X+coeff(A,i,j))
    return y
def inv_constant(A):
    assert A.degrees()[2:]==(0,0,0)
    idx=[(i,j,0,0,0) for i in range(2) for j in range(3)]
    cols=[red(A*C.from_dict({i:1})).to_dict() for i in idx]
    vals=fmpq_mat([[z.get(i,0) for z in cols] for i in idx]).solve(fmpq_mat([[int(i==0)] for i in range(6)]))
    z=C.from_dict({i:vals[j,0] for j,i in enumerate(idx) if vals[j,0]})
    assert red(z*A)==1
    return z
def quo(A,B,i):
    v=B.degrees()[i]
    assert coeff(B,i,v)==1
    Q=zero
    while A and A.degrees()[i]>=v:
        k=A.degrees()[i]
        z=coeff(A,i,k)*C.gens()[i]**(k-v)
        Q+=z;A=red(A-z*B)
    assert not A
    return Q
