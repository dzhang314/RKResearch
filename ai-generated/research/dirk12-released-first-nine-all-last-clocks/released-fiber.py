#!/usr/bin/env python3
"""The literal released mini tap gives an exact degree-seven mixed fibre."""
from fractions import Fraction as Q
from pathlib import Path
from math import lcm,gcd
from runpy import run_path
import json,sys
OLD=Path(__file__).with_name('raw-old.json')
DEF=Path(__file__).with_name('top-fiber.py')
F=run_path(str(DEF))
def normrow(a):
    d=lcm(*(x.denominator for x in a))
    R=[int(x*d) for x in a];g=gcd(*R)
    s=-1 if R[0]<0 else 1
    return tuple(v*s//g for v in R)
def load(old=OLD):
    D=json.loads(old.read_text())
    x=list(map(Q,D['c']));A=[list(map(Q,r)) for r in D['A']]
    l=[5,6,7]
    C=[A[i][3] for i in l];D=[A[i][4] for i in l]
    E=normrow([C[j-2]*D[j-1]-C[j-1]*D[j-2] for j in range(3)])
    M=[sum(v*c**5 for v,c in zip(A[i],x,strict=True))-x[i]**6/6 for i in l]
    assert sum(e*d for e,d in zip(E,M,strict=True))==0
    z=x[8]
    return x,A,tuple(x[j]/z for j in l),E
C,A,X,ell=load()
from functools import lru_cache
@lru_cache(None)
def ellX(k):return sum(e*x**k for e,x in zip(ell,X,strict=True))

def fiber(z,u,c):
    # Swap only within the local exact function's globals; no file writes.
    F['fiber'].__globals__['mini']=lambda _:((Q(0),)*5+X,None,ell,None)
    return F['fiber'](Q(0),z,u,c)

def two_variable(z,u):
    import sympy as s
    M=s.Symbol('M')
    N=s.Symbol('N')
    def add(a,b):return [a[i]+b[i] for i in range(len(a))]
    def mul(a,b):
        C=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,w in enumerate(b):C[i+j]+=u*w
        return C
    P=mul(F['poly']((z,u)),[N,-M,1])
    prim=F['ym']
    def I(k,j):return s.expand(sum(c*prim(k+i,j) for i,c in enumerate(P)))
    nu=tuple(I(i+1,3) for i in range(4))
    H=nu[0]*nu[2]-nu[1]**2
    w=nu[0]*nu[3]-nu[1]*nu[2];v=nu[1]*nu[3]-nu[2]**2
    J={j:(H*I(3,j)-w*I(2,j)+v*I(1,j)) for j in (1,2)}
    L={}
    for k in (1,2):
        L[k]=sum(c*z**(k+i)*ellX(k+i) for i,c in enumerate(P))
    q={j:L[2]*I(1,j)-L[1]*I(2,j) for j in (2,3,5)}
    B={j:6*(I(1,j)*nu[1]-I(2,j)*nu[0]) for j in (1,2)}
    E=H*(10*J[1]*q[3]-30*J[2]*q[2])+(J[1]*B[2]-J[2]*B[1])*q[5]
    return s.factor(E),(M,N)

if __name__=='__main__':
    print('relative mini clocks',X,'primitive actual tap normal',ell,flush=True)
    print('lambda reads on X powers through 6',[ellX(k) for k in range(7)],flush=True)
    for z in (Q(1,8),Q(1,4),Q(2,3)):
        r,Y=two_variable(z,2*z)
        print('z=',z,'closed two-variable equation',r,flush=True)
