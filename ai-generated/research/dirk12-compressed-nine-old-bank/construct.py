#!/usr/bin/env python3
"""Regenerate literal five-, six-, and nine-row old banks by exact operations."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from math import lcm
import json
import early5 as E

def dump(path,J):Path(path).write_text(json.dumps(J,separators=(',',':'))+'\n')
def fmt(A):return [list(map(str,r)) for r in A]

c5=tuple(map(Q,('0','7/10','2/3','1/2','1')));A5=E.matrix(c5)
dump('early5.json',dict(c=list(map(str,c5)),A=fmt(A5)))
M=run_path(str(Path(__file__).with_name('nine-old-dirty.py')))
N=M['N'];E0=N['prefix6'](Q(7,8),0); assert E0
A6,c6=E0
dump('early6.json',dict(c=list(map(str,c6)),A=fmt(A6)))
G=N['d0'](A6,c6); x,z,u=map(Q,('13/24','5/6','1/2'))
P,K=M['coefficients'](A6,c6,z);ev=N['evalp'];v=-ev(P,x)/ev(K,x);assert v==Q(71687,1244160)
pars=[Q(y.subs(M['M']['x'],x)) for y in M['fives'](A6,c6)]
A7,c7=M['build7'](A6,c6,x,G,v,pars)
A8,c8=N['p7'](A7,c7,z,G+[v])
A,c=N['p8'](A8,c8,u,G+[v])
B=N['Bmom'](c)[:6]+[[v*t**i for v,t in zip(N['d0'](A,c),c,strict=True)] for i in range(3)]
R=[N['gauss'](B,[0]*i+[1]+[0]*(8-i)) for i in range(6)]
Da=lcm(*(u.denominator for r in A for u in r));Dd=lcm(*(u.denominator for r in R for u in r))
dump('compressed9.json',dict(c=list(map(str,c)),A=fmt(A),decoder=fmt(R),params=['7/8',0,*map(str,(x,z,u))],D=Da,Dmap=Dd))
