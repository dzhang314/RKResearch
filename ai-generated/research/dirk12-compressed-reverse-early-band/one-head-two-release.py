#!/usr/bin/env python3
"""Tune two late scalar nodes via an exact (possibly singular) Möbius second cut."""
from fractions import Fraction as Q
from functools import cache
from math import prod,factorial,lcm
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path
import json,argparse
import early5 as E
M=run_path('one-head-offmesh.py'); weights,deltas,I=map(M.get,('weights','deltas','integral'))

def pol(m,T,h,a,b,R):
    base=tuple(sorted([0,m,*(q for q in T if q not in R)])); B=tuple(q for q in T if q not in (h,a,b,*R));assert len(base)==10 and len(B)==5
    A=tuple(q for q in base if q!=a);C=tuple(q for q in base if q!=b)
    pa,pb=prod(a-q for q in A),prod(b-q for q in C); da,db=prod(a-q for q in B),prod(b-q for q in B)
    p=Q(m-h,m); y=Q(m-b,m); k=y*(p*p-y*y)/6
    out=[]
    for j in (2,1,0):
        wa=I(m,A,j)/pa;wb=I(m,C,j)/pb
        d=(-Q(m,6)*I(m,B,j+1,3)+a*p**3*wa*da)/(b*db)
        out.append((d,d-k*wb))
    return list(zip(*out,strict=True))

def clocks(H):return sorted({Q(i,j) for j in range(1,H+1) for i in range(-H,H+1) if i and i!=j and E.paid(Q(i,j))},key=lambda a:(max(abs(a.numerator),a.denominator),a))

def scout(M0,H,cap):
    C=Counter();found=[];seen=set();domain=clocks(H)
    for pos,m0 in enumerate(M0):
        m=m0['m']; a,b=m0['first'],m0['second'];h=m0['heads'][0];T=tuple(sorted((h,*m0['body'])))
        for z0,u0,_ in m0['copies']:
            z,u=int(Q(z0)*m),int(Q(u0)*m);assert Q(z,m)==Q(z0) and Q(u,m)==Q(u0)
            a0,b0,h0,z0,u0=map(lambda j:Q(j,m),(a,b,h,z,u));p=1-h0
            for Ma,Mb in combinations((x for x in m0['body'] if x not in (a,b,z,u)),2):
                base={Q(v,m) for v in T if v not in (Ma,Mb)}
                for i,(c0,c1,c2) in enumerate(pol(m,T,h,a,b,(Ma,Mb))):
                    cand=domain;C['pencils']+=1
                    if not c2 and not c1:
                        if not c0:print('FREE TWO-LATE',pos,Ma,Mb,'branch',i,flush=True);C['free two late']+=1
                        continue
                    if c0*c2==c1*c1 and c2:
                        x=c1/c2
                        if x in base or x in (0,1) or not E.paid(x):continue
                        C['singular split']+=1;print('SINGULAR ONE FIXED',pos,Ma,Mb,'branch',i,'forced',x,flush=True)
                        # Since all q are allowed in this branch, fix x and enumerate q directly.
                        cand=[x]; peer=domain
                    else:peer=None
                    for x in cand:
                        if x in base:continue
                        if peer is not None:V=peer
                        else:
                            if not (d:=c2*x-c1):continue
                            V=((c1*x-c0)/d,)
                        for y in V:
                            if y in (*base,0,1,x) or (peer is None and y<x) or not E.paid(y):continue
                            if {x,y}=={Q(Ma,m),Q(Mb,m)}:continue
                            C['clock pairs paid']+=1
                            mesh=tuple(sorted((*base,x,y)));sig=(mesh,a0,b0,h0,z0,u0)
                            if sig in seen:continue
                            seen.add(sig)
                            w=weights((Q(0),Q(1),*mesh));
                            if not all(E.paid(v) for v in w.values()):continue
                            C['weights paid']+=1
                            w0,wh,wa,wb=(w[j] for j in (Q(1),h0,a0,b0))
                            if not w0 or not wh or not wa or not all(E.paid(v) for v in (wh*p/(2*w0),wa*p/(2*w0),wa*p/wh)):continue
                            C['first body paid']+=1
                            bodies=tuple(q for q in mesh if q!=h0); dd=deltas(bodies,a0,w)
                            if not all(E.paid(v) for v in dd.values()):continue
                            assert not dd[b0] or dd[b0]==wb*(1-b0)*(p*p-(1-b0)**2)/6
                            m2=lcm(*(q.denominator for q in (*bodies,h0)))
                            B=dict(m=m2,body=[int(q*m2) for q in bodies],heads=[int(h0*m2)],first=int(a0*m2),second=int(b0*m2),delta={str(int(q*m2)):str(v) for q,v in dd.items()},copies=[[str(z0),str(u0),3]],moved=[str(x),str(y)],second_offset_zero=not dd[b0])
                            found.append(B);print('PAID TWO-RELEASE',B,flush=True)
                            if cap and len(found)>=cap: print('cut by cap',dict(C),flush=True);return found
    print('two released node scout',dict(C),'candidates',len(found),flush=True);return found

if __name__=='__main__':
 p=argparse.ArgumentParser(); p.add_argument('--height',type=int,default=32);p.add_argument('--near',action='store_true');p.add_argument('--cap',type=int,default=15);a=p.parse_args()
 F=json.load(open('one-head-ap-candidates-13.json'));F=[F[8]] if a.near else F
 R=scout(F,a.height,a.cap);Path(f'two-release-candidates-{a.height}-{int(a.near)}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
