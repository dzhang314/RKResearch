#!/usr/bin/env python3
"""Exact rational dimension and unit invariance controls for the coverage theory."""
from pathlib import Path
from fractions import Fraction as F
import sys,math
HERE=Path(__file__).resolve().parent
PREVIOUS=next((d for d in (HERE.parent/'finite-step',HERE.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry') if (d/'hierarchy.py').is_file()),None)
if PREVIOUS is None:raise RuntimeError('previous finite-step theory packet not found')
sys.path.insert(0,str(PREVIOUS))
from hierarchy import Q,trees,fac,sym
from jet_fingerprint import jet_rows
def exact_form(rows,x,p,scale):
    d=jet_rows(rows,x);L=[tuple(v/(fac(t)*sym(t)*s) for v,s in zip(d(t),scale)) for t in trees(p+1)]
    B=[[sum(a*b for a,b in zip(v,u)) for v in L] for u in L]
    tr=sum(B[i][i] for i in range(len(B)));assert tr>0
    return [[a/tr for a in row] for row in B],tr
def shifted(rows,shift):
    return [[(a,tuple(i+shift for i in mon)) for a,mon in rr] for rr in rows]
def verify():
    f=[[(Q(1),(1,)),(Q(-1),(0,0))],[(Q(1),()),(Q(-2),(0,1))]]
    g=[[(Q(-1),(0,)),(Q(1),(1,1))],[(Q(3),(0,)),(Q(-1),(1,))]]
    x=[Q(1,3),Q(2,5)];y=[Q(7,8),Q(-1,2)];u=[Q(1),Q(1)]
    n=[Q(32),Q(1,8)];tau=Q(7,3)
    ff=[[(a*tau*math.prod(n[j] for j in mon)/n[i],mon) for a,mon in rr] for i,rr in enumerate(f)]
    for p in (3,5,6,7,8):
        a,s=exact_form(f,x,p,u);b,t=exact_form(g,y,p,u)
        aa,ss=exact_form(ff,[z/v for z,v in zip(x,n)],p,[1/v for v in n])
        assert a==aa and ss==s*tau**(2*(p+1))
        rep,tr=exact_form(f+shifted(f,2),x+x,p,u+u);assert rep==a and tr==2*s
        union,tr=exact_form(f+shifted(g,2),x+y,p,u+u)
        expect=[[(s*aa+t*bb)/(s+t) for aa,bb in zip(A,B)] for A,B in zip(a,b)]
        assert union==expect and tr==s+t
    print('Exact units/time-scale invariance, repeated-coordinate redundancy and direct-sum convex-mixture identity verified at orders 3 and 5–8.')
if __name__=='__main__':verify()
