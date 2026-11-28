#!/usr/bin/env python3
"""Exact field-by-field flags assembled into one integer CRT packet."""
from math import prod,gcd
from pathlib import Path
from fractions import Fraction
from itertools import chain
import hashlib,argparse,json

pmods=(13,17,19,23,151)
n=17;p=12
M=prod(pmods)
name='DIRK12BooleSeventeenPrimeCRT'
crt0=[M//s*pow(M//s,-1,s) for s in pmods]
expected_bush={13:12,17:2,19:10,23:18,151:132}
def crt(xs):
    z=sum(x*a for x,a in zip(xs,crt0,strict=True))%M
    assert all(z%p==x for p,x in zip(pmods,xs))
    return z
def fold_Nat(xs):
    if all(not isinstance(v,(list,tuple)) for v in xs):
        return crt(list(xs))
    return [fold_Nat(g) for g in zip(*xs,strict=True)]
def dot(a,b,m):return sum(v*w for v,w in zip(a,b,strict=True))%m
def act(A,b,m):return [dot(v,b,m) for v in A]
def cw(v,w,m):return [a*b%m for a,b in zip(v,w,strict=True)]
def rref(S,m):
    B={}
    for v in S:
        v=v[:]
        for i,w in sorted(B.items()):
            if v[i]:v=[(t-v[i]*r)%m for t,r in zip(v,w,strict=True)]
        k=next((i for i,t in enumerate(v) if t),None)
        if k is None:continue
        u=pow(v[k],-1,m);v=[x*u%m for x in v]
        for j,w in list(B.items()):
            if w[k]:B[j]=[(t-w[k]*r)%m for t,r in zip(w,v,strict=True)]
        B[k]=v
    return B
def scalar(c,d,m):return [pow(x,d,m) for x in c]
def read(fp,m):
    q=json.loads(fp.read_text());A,b,c=[q[k] for k in ('A','b','c')]
    assert q['characteristic']==m and (q['stages'],q['order'])==(n,p)
    assert len(A)==len(b)==len(c)==n and all(len(x)==n for x in A)
    assert all(0<=v<m for v in chain.from_iterable((b,c,*A)))
    assert A[0][0]==0 and A[1][1]*24%m==1 and all(not any(row[i+1:]) for i,row in enumerate(A))
    assert act(A,[1]*n,m)==c
    D=[{}]
    for d in range(1,p):
        S=[[((d*a-b1)%m) for a,b1 in zip(act(A,scalar(c,d-1,m),m),scalar(c,d,m),strict=True)]]
        S += [act(A,v,m) for v in D[d-1].values()]+[cw(c,v,m) for v in D[d-1].values()]
        for j in range(1,d):
            S += [cw(v,w,m) for v in D[j].values() for w in D[d-j].values()]
        L=rref(S,m)
        assert all([sum(v[i]*r[k] for i,r in L.items())%m for k in range(n)]==v for v in S)
        assert all(not dot(v,b,m) for v in L.values())
        D.append(L)
    assert all((k+1)*dot(b,scalar(c,k,m),m)%m==1 for k in range(p))
    bush=((p+1)*dot(b,scalar(c,p,m),m)-1)%m
    assert bush==expected_bush[m]
    print(f'F{m}: flags {[len(t) for t in D]}, bush defect {bush}, SHA-256 {hashlib.sha256(fp.read_bytes()).hexdigest()}',flush=True)
    return A,b,c,D,bush
def prepare(inp,out):
    FS=[read(inp/f'tableau17-f{p0}.json',p0) for p0 in pmods]
    a,b,c=(fold_Nat([X[i] for X in FS]) for i in range(3))
    pivots=[sorted(set().union(*(t[3][d] for t in FS))) for d in range(p)]
    Z=[0]*n
    Rows=[[fold_Nat([t[3][d].get(j,Z) for t in FS]) for j in pivots[d]]
            for d in range(p)]
    sel=lambda d,x:[sum(x[i]*v[j] for i,v in zip(pivots[d],Rows[d],strict=True))%M for j in range(n)]
    assert act(a,[1]*n,M)==c and 24*a[1][1]%M==1
    for d in range(p):
        assert all(not dot(b,v,M) for v in Rows[d])
        assert ((d+1)*dot(b,scalar(c,d,M),M))%M==1
        for e in range(p-d):
            assert all(sel(d+e,x)==x for x in [cw(v,w,M) for v in Rows[d] for w in Rows[e]])
        if d+1<p:
            assert all(sel(d+1,x)==x for x in [act(a,r,M) for r in Rows[d]]+[cw(c,r,M) for r in Rows[d]])
            x=[((d+1)*y-v)%M for y,v in zip(act(a,scalar(c,d,M),M),scalar(c,d+1,M),strict=True)]
            assert sel(d+1,x)==x
    defect=crt([x[-1] for x in FS]);inv=pow(defect,-1,M)
    assert ((p+1)*dot(b,scalar(c,p,M),M)-1)%M==defect and defect*inv%M==1
    print('CRT modulus',M,'union dimensions',list(map(len,pivots)),'unit-bush',defect,'inverse',inv,flush=True)
    def array(A):
        return '#['+', '.join(array(x) if isinstance(x,list) else str(x) for x in A)+']'
    D=[
    ('rows','Array (Array Nat)',a),('weights','Array Nat',b),('clocks','Array Nat',c),
    ('sizes','Array Nat',list(map(len,pivots))),('pivots','Array (Array Nat)',pivots),
    ('basisRows','Array (Array (Array Nat))',Rows)]
    s=f'abbrev M : Nat := {M}\nabbrev K := ZMod M\n\n'
    s+='\n'.join(f'def {v} : {t} := {array(q)}\n' for v,t,q in D)
    s+=f'\ndef defect : K := {defect}\ndef defectInv : K := {inv}\n'
    out.write_text(s)
if __name__=='__main__':
    c=argparse.ArgumentParser();c.add_argument('literals',type=Path);c.add_argument('out',type=Path)
    a=c.parse_args();prepare(a.literals,a.out)
