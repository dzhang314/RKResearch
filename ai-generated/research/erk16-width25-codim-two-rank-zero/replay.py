#!/usr/bin/env python3
"""Scoped width-25 rank-zero Jacobi rank and cardinal-tap checks."""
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

def product_poly(labels):
    out=[E(1)]
    for j in labels:
        out=pmul(out,[-xx[j],E(1)])
    return out

def fit_poly(seq, origin):
    return product_poly([j for j in markers if j not in seq]+([] if origin else [4]))

def row(P,mask,stop,fw,n):
    a=pmul(P,mask)
    out=[]
    for _ in range(n):
        v=prim(a,stop)
        out.append(prim(a,4)-v if fw else v)
        a=[E()]+a
    return out

def cardinal(first, source):
    P=fit_poly((source,),True)
    return row(P,[1,-1],first,True,1)[0]

def minor(R):
    a,b=R
    return a[0]*b[1]-a[1]*b[0]

def norms(seq,family):
    origin=family in ('three-origin','two-origin-extra','two-origin-exact')
    if family=='two-origin-extra':
        a,b=seq
        P=fit_poly((a,),True)
        shared=[row(P,[0,1],a,False,1)[0],cardinal(a,a),cardinal(b,b)]
        return [shared+[cardinal(a,b)],shared+[cardinal(b,a)]]
    a=seq[-1]
    first=a if family=='two-exterior-repeat' else seq[0]
    v=len(seq)+(1 if origin else 0)
    n=v-1
    P=fit_poly(seq,origin)
    assert len(P)==9-v
    reverse=row(P,[0,1],a,False,n)
    if origin:
        fw=row(P,[-1,1],first,True,n)
        return [[*reverse,*fw]] if v==2 else [[minor((reverse,fw)),cardinal(a,a)]]
    rows=[reverse,row(P,[1],first,True,n),row(P,[0,1],first,True,n)]
    if v==2:
        return [[[x for x in R][0] for R in rows]]
    rows.append(row(P,[-xx[first],1],seq[1],True,n))
    return [[minor(pair) for pair in combinations(rows,2)]]

def run():
    verify_roots()
    families=(('two-exterior',2,4,42),('two-exterior-repeat',2,4,42),
              ('three-exterior',3,10,210),('three-origin',2,4,42),
              ('two-origin-extra',2,4,42),('two-origin-exact',1,2,7))
    for family,width,count,total in families:
        covered=0
        observed=0
        for seq,size in reps(width):
            covered+=size
            for case,vals in enumerate(norms(seq,family)):
                exact=[v.norm() for v in vals]
                if observed==0:
                    assert exact==[v.matrix_norm() for v in vals]
                g=0
                for a in exact:
                    assert strip(a.denom())==1
                    g=gcd(g,strip(a.numer()))
                if family=='two-origin-exact':
                    assert all(a!=0 for a in exact)
                    status='char-zero nonzero'
                else:
                    assert g==1
                    status='all-paid gcd 1'
                code=sha256('|'.join(map(str,exact)).encode()).hexdigest()
                print(family,seq,'orbit',size,'case',case,status,'norm list sha256',code)
            observed+=1
        assert (observed,covered)==(count,total)
        print(family,'orbits',observed,'covered',covered,'matrix check PASS')

if __name__=='__main__':
    run()
