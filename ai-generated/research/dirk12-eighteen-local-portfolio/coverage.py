#!/usr/bin/env python3
"""Exact denominator and next-order numerator arithmetic for the two literals."""
from pathlib import Path
from sys import argv
from math import factorial,gcd,lcm,prod
from fractions import Fraction as Q
from hashlib import sha256
import json
S=Path(__file__).parent
files=[Path(argv[1]) if len(argv)>1 else S.parent/'dirk12-eighteen-rational-three-copy/tableau18.json',S/'tableau18-companion.json']
sha=['5b4a345f8201ff0edf578eb8577107a60225d0765264755684475945ef1f329d',
     '472dc392df012fce2fc5aae50c91409a14e2301c0096888cc9669063acb297e5']
tables=[]
def xgcd(a,b):
    r,s,u,v,p,q=a,b,1,0,0,1
    while s:
        n,t=divmod(r,s)
        r,s,u,v,p,q=s,t,v,u-n*v,q,p-n*q
    return (-u,-p,-r) if r<0 else (u,p,r)
for f,x in zip(files,sha,strict=True):
    raw=f.read_bytes()
    assert sha256(raw).hexdigest()==x
    t=json.loads(raw)
    D=t['common_denominator']
    assert D==lcm(*(Q(a).denominator for a in [*t['b'],*(a for row in t['A'] for a in row)]))
    _,_,n=xgcd(D,1)
    assert n==1
    s=[Q(t['scaled_next_'+k]) for k in ('bush','mixed')]
    assert all(D**13%q.denominator==0 for q in s)
    u,v,g=xgcd(*(q.numerator for q in s))
    assert g==1 and u*s[0].numerator+v*s[1].numerator==1
    print(f.name,'next numerator Bezout:',u,v,s[0].numerator,s[1].numerator)
    tables.append(D)
D0,D1=tables
u,v,g=xgcd(D0,D1)
assert g==gcd(D0,D1)==71700791500800 and u*D0+v*D1==g
assert factorial(12)**2%g==0 and factorial(12)%g!=0
bad=(13,17,19,29,43,101,409)
assert all(D0%p==0 and D1%p for p in bad)
print('coefficient gcd:',g)
print('denominator Bezout coefficients:',u,v)
print('coefficient gcd divides (12!)^2 with quotient',factorial(12)**2//g,'but does not divide 12!')
print('all first-tableau extra primes covered:',*bad)
