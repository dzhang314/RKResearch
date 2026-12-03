#!/usr/bin/env python3
"""Width-25 rank-two paid five- and six-label genuine port minors."""
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent.parent / 'erk16-paid-reflected-rank-one-full-band'
data = run_path(str(base / 'replay.py'))
E, xx, pmul, prim, strip, markers, reps, verify_roots = (
    data[k] for k in ('E','xx','pmul','prim','strip','markers','representatives','verify_roots')
)

def row(poly, multiplier, stop, count, forward=False):
    a=pmul(poly,multiplier)
    values=[]
    for _ in range(count):
        value=prim(a,stop)
        values.append(prim(a,4)-value if forward else value)
        a=[E()]+a
    return values

def determinant(A):
    if len(A)==2:
        a,b=A
        return a[0]*b[1]-a[1]*b[0]
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) -
            a[1]*(b[0]*c[2]-b[2]*c[0]) +
            a[2]*(b[0]*c[1]-b[1]*c[0]))

def data_rows(seq, origin, labels):
    poly=[E(1)]
    missing=[j for j in markers if j not in seq]
    if not origin:
        missing.append(4)                # 4 designates the literal 1
    for j in missing:
        poly=pmul(poly,[-xx[j],E(1)])
    assert len(poly)==9-labels
    n=labels-3
    a,b=seq[-1],seq[-2]
    rows=[row(poly,[0,1],a,n),row(poly,[0,0,1],a,n),row(poly,[0,-xx[a],1],b,n)]
    if labels==6:
        c=seq[0]
        if origin:
            rows.append(row(poly,[-1,1],c,n,True))
        else:
            rows.extend([row(poly,[1],c,n,True),row(poly,[0,1],c,n,True)])
    return rows

def run():
    verify_roots()
    for labels,origin,wanted_total,wanted_counts in (
        (5,True,840,{2:25}), (5,False,2520,{2:57,3:3}),
        (6,True,2520,{2:57,3:3}), (6,False,5040,{2:93,4:12})
    ):
        counts,covered={},0
        for j,(seq,size) in enumerate(reps(labels-(1 if origin else 0))):
            rows=data_rows(seq,origin,labels)
            covered+=size
            norms=[]
            g=0
            for index in combinations(range(len(rows)),labels-3):
                value=determinant([rows[k] for k in index])
                norm=value.norm()
                if j==0:
                    assert value.matrix_norm()==norm
                assert strip(norm.denom())==1
                norms.append(norm)
                g=gcd(g,strip(norm.numer()))
                if g==1:
                    break
            assert g==1
            counts[len(norms)]=counts.get(len(norms),0)+1
            digest=sha256('|'.join(map(str,norms)).encode()).hexdigest()
            print(labels,'origin' if origin else 'exterior',seq,'orbit',size,
                  'minor count',len(norms),'gcd 1; exact norm list sha256',digest)
        assert (covered,counts)==(wanted_total,wanted_counts)
        print(labels,'origin' if origin else 'exterior','covered',covered,
              'orbits',sum(counts.values()),'norm counts',sorted(counts.items()),
              'matrix determinant check PASS')

if __name__=='__main__':
    run()
