#!/usr/bin/env python3
"""Exact integer and split-modulus independent half-knot obstruction."""
D=[1,-27,225,-825,1485,-1287,429]
B=[D[i]*2**(6-i) for i in range(7)]
assert B==[64,-864,3600,-6600,5940,-2574,429]

def bareiss(a):
    a=[r[:] for r in a]
    old,sign=1,1
    for j in range(len(a)-1):
        k=next((k for k in range(j,len(a)) if a[k][j]!=0),None)
        assert k is not None
        if k!=j:
            a[j],a[k]=a[k],a[j]
            sign=-sign
        q=a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                a[i][k],rem=divmod(a[i][k]*q-a[i][j]*a[j][k],old)
                assert rem==0
            a[i][j]=0
        old=q
    return sign*a[-1][-1]

cols=[[0]*i+p+[0]*(5-i) for p in (D,B) for i in range(6)]
r=bareiss(list(map(list,zip(*cols))))
assert r==5275013808433623111

UV={
   101:([78,0,96,29,81,53],[13,79,69,78,63,48]),
   103:([97,69,18,45,37,57],[50,55,19,20,101,46]),
}
def coeff(f,g,i):
    return sum(f[j]*g[i-j] for j in range(len(f)) if 0<=i-j<len(g))
for p,(U,V) in UV.items():
    assert r%p!=0
    assert [(coeff(U,D,i)+coeff(V,B,i))%p for i in range(12)]==[1]+[0]*11
    print("Modular Bezout",p,U,V,"resultant residue",r%p)
print("Integer Bareiss resultant",r)

