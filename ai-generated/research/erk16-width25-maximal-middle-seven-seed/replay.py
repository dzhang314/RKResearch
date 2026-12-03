#!/usr/bin/env python3
"""The exact seven-seed width-25 last-three reverse port checks."""
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path

base=Path(__file__).resolve().parent.parent/'erk16-paid-reflected-rank-one-full-band'
lib=run_path(str(base/'replay.py'))
E,xx,pmul,prim,strip,markers,reps,verify_roots=(
    lib[k] for k in ('E','xx','pmul','prim','strip','markers','representatives','verify_roots')
)

def row(P,mask,stop,count):
    a=pmul(P,mask)
    out=[]
    for _ in range(count):
        out.append(prim(a,stop))
        a=[E()]+a
    return out

def determinant(R):
    if len(R)==2:
        a,b=R
        return a[0]*b[1]-a[1]*b[0]
    out=E()
    for i,c in enumerate(R[0]):
        if c.rows:
            out=out+c*determinant([r[:i]+r[i+1:] for r in R[1:]])*(-1 if i%2 else 1)
    return out

def rows(seq,origin,v):
    P=[E(1)]
    for j in [x for x in markers if x not in seq]+([] if origin else [4]):
        P=pmul(P,[-xx[j],E(1)])
    assert len(P)==9-v
    a,b,c=reversed(seq[-3:])
    n=v-3
    return [
        row(P,[0,1],a,n),row(P,[0,0,1],a,n),row(P,[0,0,0,1],a,n),
        row(P,[0,-xx[a],1],b,n),row(P,[0,0,-xx[a],1],b,n),
        row(P,[0,xx[a]*xx[b],-xx[a]-xx[b],1],c,n)
    ]

def run():
    verify_roots()
    for v,origin,total,wanted in (
      (6,True,2520,{2:60}),(6,False,5040,{2:93,3:12}),
      (7,True,5040,{2:93,3:9,4:3}),(7,False,5040,{2:90,3:15})
    ):
        stop,covered={},0
        for k,(seq,size) in enumerate(reps(v-(1 if origin else 0))):
            R=rows(seq,origin,v)
            vals=[]
            g=0
            for inds in combinations(range(6),v-3):
                det=determinant([R[i] for i in inds])
                q=det.norm()
                if k==0:
                    assert q==det.matrix_norm()
                assert strip(q.denom())==1
                vals.append(q)
                g=gcd(g,strip(q.numer()))
                if g==1:
                    break
            assert g==1
            covered+=size
            stop[len(vals)]=stop.get(len(vals),0)+1
            digest=sha256('|'.join(map(str,vals)).encode()).hexdigest()
            print(v,'origin' if origin else 'exterior',seq,'orbit',size,
                  'minor count',len(vals),'gcd 1; exact norm list sha256',digest)
        assert (covered,stop)==(total,wanted)
        print(v,'origin' if origin else 'exterior','covered',covered,
              'orbits',sum(stop.values()),'norm counts',sorted(stop.items()),
              'matrix determinant check PASS')

if __name__=='__main__':
    run()
