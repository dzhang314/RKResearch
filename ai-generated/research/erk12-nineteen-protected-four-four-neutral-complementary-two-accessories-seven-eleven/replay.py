#!/usr/bin/env python3
"""Exact sign-equivalent numerator of the honest-score outgoing gate."""
for p,expected in ((479,150),(653,126),(1373,695),(2029,789)):
    def val(f,x):
        return sum(v*pow(x,i,p) for i,v in enumerate(f))%p
    def J(f):
        return [0]+[(v*pow(i+1,-1,p))%p for i,v in enumerate(f)]
    D=[-1,20,-120,300,-330,132]
    roots=[a for a in range(p) if val(D,a)==0]
    assert len(roots)==5 and 0 not in roots and 1 not in roots and 132%p
    G=J([0]+D)
    assert all(val(G,z) for z in roots)
    D2=J(J([0,0,4,-4,1]));D3=J(D2)
    product=1;n=0
    for u in roots:
        for z in roots:
            if u==z: continue
            t=u*pow(2,-1,p)%p
            e=z*pow(t,-1,p)%p
            for a in roots:
                if a==z: continue
                x=a*pow(t,-1,p)%p
                v=((val(D3,x)-(x-e)*val(D2,x))*val(G,z)-val(D3,e)*val(G,a))%p
                assert v
                product=product*v%p;n+=1
    assert (n,product)==(80,expected)
    print(f"Exact fixed split {p}: all {n} genuine orientations, product {product}.")
