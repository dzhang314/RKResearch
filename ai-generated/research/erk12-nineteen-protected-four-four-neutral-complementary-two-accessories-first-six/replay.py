#!/usr/bin/env python3
"""Physical 6/7 repeat: double primitive of the scalar donor hull."""
for q,expected in ((479,5),(1373,194),(2029,261)):
    def val(f,x):
        return sum(c*pow(x,i,q) for i,c in enumerate(f))%q
    def J(f):
        return [0]+[(v*pow(i+1,-1,q))%q for i,v in enumerate(f)]
    def mul(a,b):
        z=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j]=(z[i+j]+x*y)%q
        return z
    roots=[a for a in range(q) if not val([-1,20,-120,300,-330,132],a)]
    assert len(roots)==5 and 0 not in roots and 1 not in roots and 132%q
    n=0;product=1
    for p in roots:
        for z in roots:
            if p==z: continue
            B=[0,1]
            for x in (p*pow(2,-1,q)%q,p,z):
                B=mul(B,[-x,1])
            primitive=J(J(B))
            for a in roots:
                v=val(primitive,a)
                assert v
                product=product*v%q;n+=1
    assert (n,product)==(100,expected)
    print(f"Exact split {q}: all {n} orientations, product {product}.")
