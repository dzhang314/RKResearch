#!/usr/bin/env python3
"""All-paid original univariate minors for the two repeated outer-stops."""
from hashlib import sha256
from itertools import combinations
from math import gcd
from flint import fmpq as F, fmpq_poly as P

u=P([0,1])
paid=(2,3,5,7,11,13)

def strip(n):
    n=abs(int(n))
    for p in paid:
        while n and n%p==0:
            n//=p
    return n

def exact(a,b):
    q,r=divmod(a,b)
    assert r==0
    return q

def determinant(A):
    if len(A)==2:
        a,b=A
        return a[0]*b[1]-a[1]*b[0]
    return sum(((-1)**j*a*determinant([R[:j]+R[j+1:] for R in A[1:]])
                for j,a in enumerate(A[0]) if a),P())

def outer(shared):
    out=[[],[],[],[]]
    for j in range(5):
        out[0].append(u**j/(j+2))
        out[1].append(u**j/(j+3))
        A=F(1,(j+1)*(j+2))
        B=F(2,(j+1)*(j+2)*(j+3))
        if shared:
            ra=A-u**(j+1)/(j+1)+u**(j+2)/(j+2)
            rb=B-u**(j+1)/(j+1)+2*u**(j+2)/(j+2)-u**(j+3)/(j+3)
            A=exact(ra,(1-u)**2)
            B=exact(rb,(1-u)**3)
        out[2].append(P(A) if not shared else A)
        out[3].append(P(B) if not shared else B)
    return out

def check_unit_denominator(a):
    assert strip(a.denom())==1

def run():
    for shared,wanted in ((True,5),(False,3)):
        M=outer(shared)
        cut=u*(u-1)**(1 if shared else 2)
        q=[exact((-1)**i*determinant([r[:i]+r[i+1:] for r in M]),cut)
           for i in range(5)]
        for row in (*M,q):
            for a in row:
                for c in a:
                    check_unit_denominator(c)
        if shared:
            assert q[4]==P([F(1,259200)])
            assert strip(q[4][0].denom())==1
        else:
            r=q[0].resultant(q[2])
            check_unit_denominator(r)
            assert strip(r.numer())==1
        m=[sum((a*(F(1,(k+j+3)*(k+j+4))-u/((k+j+2)*(k+j+3)))
                for j,a in enumerate(q)),P()) for k in range(9)]
        M=[[m[i+j] for j in range(4)] for i in range(6)]
        rowsets=list(combinations(range(6),4))
        minors=[determinant([M[i] for i in I]) for I in rowsets]
        g=0
        vals=[]
        for i,N in enumerate(minors[1:],1):
            val=minors[0].resultant(N)
            check_unit_denominator(val)
            g=gcd(g,strip(val.numer()))
            vals.append(val)
            print('shared' if shared else 'zero-last',rowsets[i],
                  'degree',N.degree(),'stripped gcd',g)
            if g==1:
                break
        assert g==1 and len(vals)==wanted
        print('shared' if shared else 'zero-last',
              'cofactor rank PASS; selected moment resultants',
              len(vals),'exact norm list sha256',
              sha256('|'.join(map(str,vals)).encode()).hexdigest())

if __name__=='__main__':
    run()
