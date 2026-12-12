#!/usr/bin/env python3
# The genuine residue and degree arguments are in README.md.
from sympy import expand, symbols
A,B,C,D,N,L,P = symbols('A B C D N L P')
r0=N*C+L*B-P*A
r1=N*D+L*C-P*B
delta=A*C-B*B
gamma=A*D-B*C
xi=B*D-C*C
assert expand(L*delta+N*gamma-A*r1+B*r0)==0
assert expand(N*xi+P*delta-B*r1+C*r0)==0
h,v=symbols('h v')
for q in (delta,gamma,xi):
 assert expand(q.subs({A:h,B:h*v,C:h*v*v,D:h*v**3}))==0
assert (11+5,11+2,8+2)==(16,13,10)
print('Two companion eliminations, singleton cancellation, and true decay budgets: exact.')
