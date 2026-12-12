#!/usr/bin/env python3
# Pointwise polynomial and original local moment identities from the written proof.
from sympy import Matrix, expand, symbols
p, rr, eta, v, w, F, M, N = symbols('p rr eta v w F M N')
marker = F-v*M-w*N
square = v*v-v*rr-eta*p*w
Q = N*v*v+(eta*p*M-N*rr)*v-eta*p*F
assert expand(Q-N*square+eta*p*marker) == 0
h0,h1,u0,u1 = symbols('h0 h1 u0 u1')
assert expand((h0+h1)*(h0*u0*u0+h1*u1*u1)-(h0*u0+h1*u1)**2
              -h0*h1*(u1-u0)**2)==0
assert Matrix([[h0,h1],[h0*u0,h1*u1]]).det() == h0*h1*u1-h0*h1*u0
print('Pointwise quadratic, double-pole coefficient, and two-peer residue determinant: exact.')
