#!/usr/bin/env python3
"""Exact controls for missing principal terms and the weak branch profile."""
from fractions import Fraction as F
from itertools import product
from hierarchy import (size,trees,fac,branch,weights,exact_profile,Q)
def chain4(a,b):
    return [[],[1],[0,1],[0,0,1]],[F(1,2),F(1,2)-a,a-b,b]
def unit_ref(idf,z):
    return 1+z+z*z/2+idf[0]*z**3+idf[1]*z**4
def linear_cross():
    a,b=chain4(F(1,6),F(0)),chain4(F(1,8),F(0))
    for t in a,b:
        W=weights(t)
        assert W(())==1 and W(((),))==F(1,2) and W(((),()))==F(1,2)
    z=F(-2)
    assert unit_ref((F(1,6),0),z)==F(-1,3)
    assert unit_ref((F(1,8),0),z)==0
    # At |z|=1/4, 0 < exp(z)-P3(z) < |z|^4/24 by alternating series.
    # beta's change raises P3(z) by |z|^3/24; thus even worst tail bound
    # is less than half the separating distance.
    z=F(-1,4)
    a0=unit_ref((F(1,6),0),z);b0=unit_ref((F(1,8),0),z)
    assert -1<a0<b0<1 and 0<abs(z)**4/24<(b0-a0)/2
    # Another pair has identical every order <=3 tree weight, yet the
    # linear orders are three and four respectively.
    c=chain4(F(1,6),F(1,24))
    assert all(weights(a)(t)==weights(c)(t) for n in range(1,4) for t in trees(n))
    assert exact_profile(a,2)['linear_order']==3 and exact_profile(c,2)['linear_order']==4
def basis_tables(n):
    ts=[t for k in range(1,n+1) for t in trees(k)];N=len(ts);basis={};piv=[]
    b=[0]*(n-1)+[1]
    for bits in product(range(2), repeat=n*(n-1)//2):
        rows=[];l=0
        for i in range(n):rows.append(list(bits[l:l+i]));l+=i
        W=weights((rows,b));v=list(map(F,(W(t) for t in ts)));v.append(F(0))
        for i,u in sorted(basis.items()):
            if v[i]:a=v[i];v=[x-a*y for x,y in zip(v,u)]
        i=next((j for j,x in enumerate(v) if x),None)
        if i is None:continue
        basis[i]=[x/v[i] for x in v];piv.append(rows)
        if len(basis)==N:break
    assert len(piv)==N
    return ts,piv
def solve(A,b):
    n=len(b);M=[list(map(F,aa))+[F(v)] for aa,v in zip(A,b)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]);M[i],M[j]=M[j],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in range(n):
            if j!=i:
                u=M[j][i];M[j]=[x-u*y for x,y in zip(M[j],M[i])]
    return [row[-1] for row in M]
def arbitrary_defect():
    n=5;ts,basis=basis_tables(n);T0=next(t for t in trees(n) if branch(t)==2)
    desired=[F(1+int(t==T0),fac(t)) for t in ts]
    W=[weights((A,[0]*(n-1)+[1])) for A in basis];cs=solve([[w(t) for w in W] for t in ts],desired)
    A=[];b=[]
    for a,c in zip(basis,cs):
        if not c:continue
        s=len(b);A.extend([([0]*s)+list(row) for row in a]);b.extend([0]*(n-1)+[Q(int(c.numerator),int(c.denominator))])
    w=weights((A,b))
    assert all(w(t)==x for t,x in zip(ts,desired))
    pr=exact_profile((A,b),4)
    assert pr['branchMax']==['0','0','1']
    print('Constructed ERK of classical order 4, linear order',pr['linear_order'],'with',len(b),'stages and all principal defects zero except one two-branch tree. Relative branch profile',pr['branchMax'])
    return A,b
if __name__=='__main__':
    linear_cross()
    print('Linear rank reversal within common stability, and all-principal-weight tie with differing linear orders checked exactly.')
    arbitrary_defect()
