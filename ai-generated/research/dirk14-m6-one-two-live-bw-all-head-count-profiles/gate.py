#!/usr/bin/env python3
"""Exact standard/direct residue checks for the seven saturated formal counts."""
from fractions import Fraction as Q
from math import prod
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = bool(argv[1:])

def polyval(p, x):
    return sum(v*x**j for j,v in enumerate(p))

def mul(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out

def hull(nodes):
    p=[1]
    for t in nodes:
        p=mul(p,[-t,1])
    return p

def residues(nodes, p):
    if direct:
        return {t:polyval(p,t)/prod(t-x for x in nodes if x!=t) for t in nodes}
    h=hull(nodes)
    dh=[j*h[j] for j in range(1,len(h))]
    return {t:polyval(p,t)/polyval(dh,t) for t in nodes}

def check_moments(nodes, numerator, weights, upto):
    if direct:
        # Independent successive divided differences for the top Lagrange coefficient.
        for j in range(upto+1):
            stage = [polyval(numerator,t)*t**j for t in nodes]
            for k in range(1,len(nodes)):
                stage = [(v-u)/(nodes[i+k]-nodes[i])
                         for i,(u,v) in enumerate(zip(stage,stage[1:]))]
            assert stage==[0]
    for j in range(upto+1):
        assert sum(t**j*weights[t] for t in nodes)==0

fixed=[Q(i,8) for i in range(7)]
count=0
for m,h,e in ((11,3,1),(12,3,0),(12,2,1),(13,2,0),(13,1,1),(14,1,0),(14,0,1)):
    if h:
        js=fixed[:h]
        shared=js[-1:]
        a=fixed[h:h+e]
    else:
        js=[]; shared=[]; a=fixed[:1]
    hh=hull(a)
    ff=[t for t in fixed if t not in js]
    fh=hull([t for t in ff if t not in a])
    u=hull([Q(-11-j) for j in range(3-h)])
    s=mul(hull(js),u)
    rh=[1,2] if not e else [2]
    rr=mul(hh,rh)
    k=shared+[Q(2+i,1) for i in range(m-len(shared))]
    b=u
    v=[-z for z in fh]
    n=[-z for z in mul(mul(u,u),rh)]
    dd=residues(ff+k,n)
    qq=residues(a+k,b)
    qw=residues(k,v)
    # Moment conditions and actual fixed/headless cancellation.
    check_moments(a+k,b,qq,10)
    check_moments(k,v,qw,6)
    check_moments(ff+k,n,dd,13)
    removed=[t for t in js if t not in k]
    original_n=mul(hull(removed),n)
    old=residues([t for t in fixed if t not in shared]+k,original_n)
    for t in set(fixed+k+a):
        g=polyval(hull(fixed),t); st=polyval(s,t); rt=polyval(rr,t)
        assert g*qq.get(t,0)+st*qw.get(t,0)==0
        assert g*dd.get(t,0)+st*rt*qq.get(t,0)==0
        assert old[t]==dd.get(t,0)
    assert all(qw[t]!=0 for t in k)
    assert len(n)-1==m-8-h
    assert 2*(len(s)-1)+(len(rr)-1)==7
    assert len(ff+k)==m+7-h
    count+=1
assert count==7
print("Seven exact formal-count profiles: original and canceled ordinary residues, pooled moment orders, and strict signed head support verified.")
