#!/usr/bin/env python3
"""Certify the nonzero G(a) guard for the first actual d-live gap."""
from itertools import permutations
from math import prod
from sys import argv
import poly_engine as E
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
for p in (1237,202751,202987):
    roots=E.set_prime(p,direct)
    rows=[]
    for a,b,c,r in permutations(roots,4):
        vals=E.row((a,b,c,r),(0,1,E.div(3*a,2),E.div(9*a*a,5)))
        A=(b-a)*vals[1]%p
        B=(c-a)*vals[2]%p
        C=(r-a)*vals[3]%p
        A=E.div(-A,C)
        B=E.div(-B,C)
        def equations(X,Y):
            P,p2,p1,U,V,L1=E.opening(a,b,c,r,X,Y)
            Z=A*X+B*Y
            return P,p2*Z*Z+p1*Z+X*Y*U,L1*Z+X*Y*V
        rows.append((C,*E.two_resultants(equations,(3,3),(10,10),2,(0,1))))
    assert len(rows)==360
    print(p,"360 orderings; linear, origin, two degree-eight leading and Sylvester products",
          *(prod(v)%p for v in zip(*rows)))
