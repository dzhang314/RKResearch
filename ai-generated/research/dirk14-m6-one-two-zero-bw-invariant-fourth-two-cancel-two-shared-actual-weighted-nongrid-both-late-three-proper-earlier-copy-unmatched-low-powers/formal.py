#!/usr/bin/env python3
from sys import argv
from flint import fmpq_mpoly_ctx
assert argv[1:] in ([],['direct'])
C=fmpq_mpoly_ctx.get(("b","c")); b,c=C.gens()
d=b*b*c-b*b-b*c-b+c;n=3*c**4-2*(b+1)*c**3
assert n-c*d==-c*(c-1)*(b-c)*(b+3*c+1)
assert d.subs({0:-1})==3*c
assert n.subs({0:-1})==3*c**4
# Cleared factors at the two apparent singular linear solves.
assert 3*(d.subs({1:0}))==-3*b*b-3*b
assert (2*(b*b-b+1)*(b+1)-3*b*b-3*b)==(b+1)*(2*b-1)*(b-2)
assert c*(c-1)*(c-2)==c**3-3*c*c+2*c
print("Exact unmatched rate guards and zero-sum/low-power factor removals verified.")

