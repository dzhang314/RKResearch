#!/usr/bin/env python3
"""Direct arithmetic of the fully paid first nontrap versus its unavoidable second tap."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
P=run_path(str(Path(__file__).with_name('one-head-offmesh.py')))
W=P['weights']; D=P['deltas']; h,a,b=map(Q,('5/4','3/2','11/8'))
B=tuple(map(Q,('1/8','1/4','3/8','1/2','5/8','3/4','7/8','11/8','3/2')))
w=W((Q(0),Q(1),h,*B)); d=D(B,a,w); p=1-h; y=1-b
assert (w[1],w[h],w[a],w[b])==tuple(map(Q,('-3/550','148/31185','962/5145525','-1184/735075')))
assert (d[a],d[b])==(-w[a]*p**3,w[b]*y*(p*p-y*y)/6)
K=(w[h]*p/(2*w[1]),w[a]*p/(2*w[1]),w[a]*p/w[h]);assert K==tuple(map(Q,('185/1701','481/112266','-13/1320')))
R=(y-p)/4;T=(y/4-R)*d[b]/d[a];assert R==-Q(1,32) and T==Q(35,208)
print('actual head/first body strict taps',K)
print('forced second diagonal and first body tap',R,T,'outside prime 13')
