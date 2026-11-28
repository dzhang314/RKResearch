#!/usr/bin/env python3
"""Exact coefficient-denominator and next-order integer certificates."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,lcm
import json,sys

def bez(a,b):
    v,w,x,y,s,t=a,b,1,0,0,1
    while w:
        q,r=divmod(v,w)
        v,w,x,y,s,t=w,r,y,x-q*y,t,s-q*t
    return (x,s,v) if v>=0 else (-x,-s,-v)
def strip(n):
    while (g:=gcd(n,2310))>1:n//=g
    return n

Z=json.loads(Path(__file__).with_name('tableau17-late-zero.json').read_text())
D0=5039374016687003004211200
D=Z['common_denominator']
assert D==lcm(*(Q(t).denominator for row in Z['A'] for t in row),*(Q(t).denominator for t in Z['b']))
C=D%D0;u,v,g=bez(D0,C)
assert g==gcd(D0,D)==425197643731660800 and strip(g)==13*17*23
assert u*D0+v*C==g and D0%g==D%g==0
print('old D, new D',D0,D)
print('remainder, gcd, Bezout for D0/remainder:',C,g,u,v)
print('outside overlap:',strip(g))
J=tuple(Q(Z['scaled_next_'+p]) for p in ('bush','tall','mixed'))
assert all(D**13%x.denominator==0 for x in J)
roots=tuple(x.numerator for x in J)
a,b,target=bez(*roots[:2]);assert target==1 and a*roots[0]+b*roots[1]==1
print('next numerators and bush/tall Bezout:',roots,(a,b,0))
data=dict(old_denominator=D0,new_denominator=D,old_mod_remainder=C,gcd=g,
          gcd_outside_factorial=strip(g),gcd_bezout_old_rem=[u,v],
          next_numerators=roots,next_bezout=[a,b,0])
if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(data,separators=(',',':'))+'\n')
