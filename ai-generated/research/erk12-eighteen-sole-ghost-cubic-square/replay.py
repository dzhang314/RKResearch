#!/usr/bin/env python3
from itertools import combinations
from math import prod

D=[-1,20,-120,300,-330,132]
for p,roots,d,expected in [(181,[52,81,91,101,130],2,(40,81,52)),
                            (283,[69,106,142,178,215],3,(30,227,133))]:
    assert 132%p and len(set(roots))==5 and not set(roots)&{0,1}
    assert all(sum(a*x**k for k,a in enumerate(D))%p==0 for x in roots)
    def factor(s):
        f=[1]
        for z in s:
            f=[-z*f[0]]+[f[k-1]-z*f[k] for k in range(1,len(f))]+[f[-1]]
        return f
    def M(G,u,j):
        return sum(a*pow(u,k+j+2,p)*pow(k+j+2,-1,p)
                   for k,a in enumerate(G))%p
    a0=[]; values=[]
    for s in combinations(roots,d):
        G=factor(s)
        for u in [x for x in roots if x not in s]+[1]:
            A,B,C=[M(G,u,i) for i in range(3)]
            a0.append(A)
            values.append((A*C-B*B)%p if d==2 else M(G,B*pow(A,-1,p)%p,0))
    assert (len(values),prod(a0)%p,prod(values)%p)==expected
print("PASS: exact cubic mod283 and quadratic mod181 all-factor traces")
