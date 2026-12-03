#!/usr/bin/env python3
"""The paid width-25 rank-one five-label determinants."""
from hashlib import sha256
from math import gcd
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent.parent / 'erk16-paid-reflected-rank-one-full-band'
data = run_path(str(base / 'replay.py'))
E, xx, pmul, prim, strip, markers, reps, verify_roots = (
    data[k] for k in ('E','xx','pmul','prim','strip','markers','representatives','verify_roots')
)

def row(poly, multiplier, stop, forward=False):
    a = pmul(poly, multiplier)
    values = []
    for _ in range(3):
        value = prim(a,stop)
        values.append(prim(a,4)-value if forward else value)
        a = [E()]+a
    return values

def determinant(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) -
            a[1]*(b[0]*c[2]-b[2]*c[0]) +
            a[2]*(b[0]*c[1]-b[1]*c[0]))

def data_rows(seq, origin):
    poly=[E(1)]
    missing=[j for j in markers if j not in seq]
    if not origin:
        missing.append(4)                # 4 designates the literal 1
    for j in missing:
        poly=pmul(poly,[-xx[j],E(1)])
    assert len(poly)==4
    a,b=seq[-1],seq[-2]
    rows=[row(poly,[0,1],a),row(poly,[0,0,1],a),row(poly,[0,-xx[a],1],b)]
    c=seq[0]
    if origin:
        rows.append(row(poly,[-1,1],c,True))
    else:
        rows.extend([row(poly,[1],c,True),row(poly,[0,1],c,True)])
    return rows

def run():
    verify_roots()
    for origin,wanted_total,wanted_counts in (
        (True,840,{2:25}), (False,2520,{2:56,3:4})
    ):
        counts,covered={},0
        for j,(seq,size) in enumerate(reps(4 if origin else 5)):
            rows=data_rows(seq,origin)
            covered+=size
            nums=[]
            g=0
            for i,third in enumerate(rows[2:]):
                value=determinant(rows[0],rows[1],third)
                norm=value.norm()
                if j==0:
                    assert value.matrix_norm()==norm
                assert strip(norm.denom())==1
                nums.append(norm)
                g=gcd(g,strip(norm.numer()))
                if i>=1 and g==1:
                    break
            assert g==1
            counts[len(nums)]=counts.get(len(nums),0)+1
            digest=sha256('|'.join(map(str,nums)).encode()).hexdigest()
            print('origin' if origin else 'exterior',seq,'orbit',size,
                  'minor count',len(nums),'gcd 1; exact norm list sha256',digest)
        assert (covered,counts)==(wanted_total,wanted_counts)
        print('origin' if origin else 'exterior','covered',covered,
              'orbits',sum(counts.values()),'norm counts',sorted(counts.items()),
              'matrix determinant check PASS')

if __name__=='__main__':
    run()
