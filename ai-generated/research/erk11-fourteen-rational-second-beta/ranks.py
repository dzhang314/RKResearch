#!/usr/bin/env python3
"""Second, grade-catalog rooted enumerator. Joint coefficient ranks and stage-six obstruction."""
from verify import Q,HERE,dot
from math import prod,factorial
import json
def catalog(n):
    T=[()];sz=[1]
    def parts(r,j=0):
        if r==0:
            yield ();return
        for i in range(j,len(sz)):
            if sz[i]>r:break
            for p in parts(r-sz[i],i):yield (i,)+p
    for d in range(2,n+1):
        trees=list(parts(d-1));T+=trees;sz+=[d]*len(trees)
    return T,sz
def echelon(rows):
    basis={}
    for row in rows:
        r=row.copy()
        for i in range(len(r)):
            x=r[i]
            if not x:continue
            if i not in basis:
                basis[i]=[y/x for y in r];break
            r=[a-x*b for a,b in zip(r,basis[i])]
    return basis
def test(name):
    z=json.loads((HERE/(name+'.json')).read_text());A=[list(map(Q,r))for r in z['A']];w=list(map(Q,z['b']))
    T,S=catalog(9);raw=[];acted=[]
    for t,n in zip(T,S):
        r=[prod(acted[k][j]for k in t)for j in range(14)]
        assert dot(w,r)==Q(factorial(n-1),factorial(n+2))
        raw.append(r);acted.append([n*dot(old,r)for old in A])
    base=[r[:11]for r,s in zip(raw,S)if s<=6]
    aug=[r[:11]+[Q(n==s)for s in range(1,7)]for r,n in zip(raw,S)if n<=6]
    p=echelon(base);q=echelon(aug);assert len(p)==11 and len(q)==13
    ali=[q[j][11:]for j in sorted(q)if j>=11]
    print(name,'first-eleven raw/joint ranks through size six',len(p),len(q),'independent nominal basis')
    for a in ali: print('   ',','.join(map(str,a)))
    A8=[[q0 for q0 in r]for r,n in zip(raw,S)if n<=8]
    rho=[Q(factorial(n-1),factorial(n+1))for n in S if n<=8]
    assert len(echelon(A8))==14 and len(echelon([r+[v]for r,v in zip(A8,rho)]))==15
if __name__=='__main__':
    for fn in ['compact','interval']:test(fn)
