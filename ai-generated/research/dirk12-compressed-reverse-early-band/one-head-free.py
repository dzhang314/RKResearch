#!/usr/bin/env python3
"""Complete free one-clock fibre: use the actual unit moving-site score numerator."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as Q
from math import lcm
import json
M=run_path('one-head-offmesh.py'); R=run_path('quick-paid-L.py');
weights,deltas,I=map(M.get,('weights','deltas','integral'));V=R['signed_census'](); paid,unit=map(R.get,('paid','unit'))
Qnodes=tuple(Q(i,12) for i in (0,1,3,4,5,6,8,9,10,11,12)); h,a,b,z,u=map(Q,('2/3','1/3','5/12','5/6','1/2')); p=1-h
assert I(12,(0,1,3,4,5,6,8,9,10,11,12),0)/12**11==Q(1,109486080) and unit(Q(1,109486080))
assert M['second_gate'](12,(1,2,3,4,5,6,8,9,10,11),8,4,5,2)==[(0,Q(-1,12000)),(0,Q(-1,2000))]
J=[]; pins=[]; F=[]
for x in V:
    if x in Qnodes or not all(unit(x-y) for y in Qnodes):continue
    pins.append(x)
    w=weights((*Qnodes,x)); assert all(paid(v) for v in w.values())
    if not w[1] or not w[h] or not w[a]: continue
    G=(w[h]*p/(2*w[1]),w[a]*p/(2*w[1]),w[a]*p/w[h],w[b]*(1-b)/(2*w[1]))
    if not all(paid(v) for v in G):continue
    B=tuple(sorted(t for t in (*Qnodes,x) if t not in (0,1,h)))
    D=deltas(B,a,w); assert all(paid(v) for v in D.values()) and D[b]==0
    m=lcm(*(q.denominator for q in (*B,h)))
    print('paid causal first and silent second',x,'taps',G)
    J.append(dict(m=m,body=[int(q*m) for q in B],heads=[int(h*m)],first=int(a*m),second=int(b*m),delta={str(int(q*m)):str(v) for q,v in D.items()},copies=[[str(z),str(u),3]],offmesh=str(x),second_offset_zero=True))
print('all-height free fibre: exact unit-gap candidates',len(pins),'paid first and second',len(J), 'all pins',pins)
Path('free-one-head-candidates.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
