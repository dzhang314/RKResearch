#!/usr/bin/env python3
"""Exact stress tests of the causal quotient and signed Hermite comparisons.

The synthetic matrix checks these linear-algebraic interfaces, not RK order.
"""
from sympy import Matrix, Rational as Q, cancel, diag, diff, eye, symbols, zeros

# Five blind physical positions, split into three clock blocks. Two retained
# blind reads are the sum at clock 2 and difference at clock 3.
c = [0,2,2,2,4,3,3,7,5,1]
pivots = [0,2,3,4,6,8]
Phi = zeros(len(pivots),len(c))
for i,j in enumerate(pivots):
    Phi[i,j]=1
Phi[2,1]=1
Phi[4,5]=-1
w = Matrix([0,1,3,1,0,-1,3,9,2,0])
G = Phi*w
assert list(G)==[0,3,2,0,4,2]
old = Phi.copy()
# A later blind head collides with the clock-2 literal head. Its clean
# remainder has nonzero scalar mass, and the clock-3 head has zero mass.
Phi[2,:] = Phi[2,:]-Q(2,3)*Phi[1,:]
g=Phi*w
lam=Phi*Matrix([1]*len(c))
assert list(g)==[0,3,0,0,4,2]
assert list(lam)==[1,1,Q(4,3),1,0,1]
C = diag(*c)
D=diag(*(c[j] for j in pivots))
assert Phi*C==D*Phi
assert old*C==D*old
assert Phi.nullspace()==old.nullspace()
embed=eye(len(c))[:,pivots]
B=Phi*embed
section=embed*B.inv()
assert Phi*section==eye(len(pivots))
assert all(section[k,j]==0 for j,p in enumerate(pivots) for k in range(p))
for h in range(4):
    assert Phi*C**h*w==D**h*g
def strict(M):
    return all(M[i,j]==0 for i in range(M.rows) for j in range(i,M.cols))
A=Matrix(len(c),len(c),lambda i,j: (i+2*j+1) if i>j else 0)
assert strict(Phi*A*section)
assert strict(Phi*A*embed)
assert (Phi*A*section*Phi-Phi*A) == -Phi*A*(eye(len(c))-section*Phi)
print("Exact causal homogeneous section, colliding head, zero scalar mass and strict compressed advance checked.")

x,xi,xj,x3,x4,t3,t4 = symbols("x xi xj x3 x4 t3 t4")
L3=(x-xi)*(x-xj)*(x-x3)
log3=cancel(diff(L3,x,2).subs(x,xi)/diff(L3,x).subs(x,xi))
B3=(x-xj)**2*(x-x3)
B4=(x-xj)**2*(x-x3)**2
def ratio(B):
    return cancel(-diff(B,x).subs(x,xi)/B.subs(x,xi))
assert cancel(ratio(B4)+log3)==0
assert cancel(ratio(B3)+log3-1/(xi-x3))==0
left=log3+2/xi
assert cancel((2/xi-1/(t3*(xi-x3)))-ratio(B3) -(left-(1+1/t3)/(xi-x3)))==0
assert cancel((2/xi-1/(t4*(xi-x4)))-ratio(B4) -(left-1/(t4*(xi-x4))))==0
assert cancel(((1+1/t3)/(xi-x3)).subs(t3,-1))==0
print("Exact two Hermite ratios agree with the written zero-scalar-mass contradiction.")
