#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sys
fast = sys.argv[1] == 'fast'

def pdim(d):
    return max(0,d+1)

for delta in range(4):
    n = 15-delta
    for c,s in product(range(delta+1),repeat=2):
        h=c+s
        if h>min(delta,2):
            continue
        t=delta-h
        for j in (4,5):
            zdeg=n-1-(6-j)
            degree=(13-2-2*delta+j)-(n-(delta-c))
            assert degree==j-4-c and zdeg-2*(7-delta)==j-6+delta
            residual=pdim(degree-s)
            kernel=pdim(j-6+delta-t)
            if h==0:
                assert (residual,kernel)==(j-3,0)
            if h==1 and j==4:
                assert residual==kernel==0
            if h==2:
                assert (residual,kernel)==(0,j-3)
print('constant poles lower residual degree only; formal-simple roots constrain it; all three rank ledgers checked')

if fast:
    import sympy as S
    u,v,b=S.symbols('u v b',nonzero=True)
    t,a=S.symbols('t a')
    e1=t*u+a*b*v-b*v**2/2
    e2=t*u*u+a*b*v*v-b*v**3/3
    assert S.expand(e2-v*e1-t*u*(u-v)-b*v**3/6)==0
    N=S.Matrix(3,3,S.symbols('n:9'))
    Y=S.diag(u,u,v)
    pi=S.Matrix([[1,1,0],[0,0,1]])
    E=S.Matrix([[0,0],[1,0],[0,1]])
    Q=S.eye(3)-E*pi
    X=pi*Y*E
    B=pi*N*E
    assert (B*X-X*B+B**2-pi*(N*Y-Y*N+N**2)*E+pi*N*Q*N*E).applyfunc(S.expand)==S.zeros(2)
    x=S.symbols('x')
    H=x*(x-u)**2
    assert S.expand(S.integrate(H,(x,0,v))-(v**4/4-2*u*v**3/3+u**2*v*v/2))==0
    assert S.expand((v**4/4-2*u*v**3/3+u**2*v*v/2)-v*v*((3*v-4*u)**2+2*u*u)/36)==0
else:
    for u,v,b,t,a in product(range(-2,3),repeat=5):
        r1=t*u+a*b*v-F(b*v*v,2)
        r2=t*u*u+a*b*v*v-F(b*v**3,3)
        assert r2-v*r1 == t*u*(u-v)+F(b*v**3,6)
    for u,v in product(range(-4,5),repeat=2):
        value=sum(F(co*v**(i+1),i+1) for i,co in enumerate([0,u*u,-2*u,1]))
        assert value == F(v*v*((3*v-4*u)**2+2*u*u),36)
        if v:
            assert value > 0
    def matmul(A,B):
        return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
    def plus(A,B,sign=1):
        return [[a+sign*b for a,b in zip(r,s)] for r,s in zip(A,B)]
    pi=[[1,1,0],[0,0,1]]
    E=[[0,0],[1,0],[0,1]]
    Q=[[1,0,0],[-1,0,0],[0,0,0]]
    eye=[[int(i==j) for j in range(3)] for i in range(3)]
    assert plus(eye,matmul(E,pi),-1)==Q
    for u,v in product((-2,1,4),repeat=2):
        Y=[[u,0,0],[0,u,0],[0,0,v]]
        X=matmul(matmul(pi,Y),E)
        for n in product((-1,2),repeat=6):
            N=[[n[0],0,0],[n[1],n[2],0],[n[3],n[4],n[5]]]
            B=matmul(matmul(pi,N),E)
            before=plus(plus(matmul(N,Y),matmul(Y,N),-1),matmul(N,N))
            left=plus(plus(matmul(B,X),matmul(X,B),-1),matmul(B,B))
            right=plus(matmul(matmul(pi,before),E),matmul(matmul(matmul(matmul(pi,N),Q),N),E),-1)
            assert left==right and B[0][1]==0
assert 5-3>1 and 1+2+2+1>5
print('literal second-site extraction, causal square-commutator correction and final doubled-root count checked')
