from functools import reduce
from itertools import combinations
from math import comb, isqrt
from sys import argv
mode=argv[1] if len(argv)>1 else 'standard'
assert mode in ('standard','direct')
L=[(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert L==[-1,56,-756,4200,-11550,16632,-12012,3432]
# The standard mode integrates actual coefficient columns then evaluates.
# The direct mode integrates after the change of variables x = z*t.
for mod, expected_roots, expected_prod in (
    (643,(69,101,265,322,379,543,575),11),
    (673,(122,129,309,337,365,545,552),162),
):
    assert all(mod%d for d in range(2,isqrt(mod)+1)) and L[-1]%mod
    def ev(a,x):
        v=0
        for c in a[::-1]: v=(v*x+c)%mod
        return v
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): c[i+j]=(c[i+j]+u*v)%mod
        return c
    nodes=tuple(x for x in range(mod) if ev(L,x)==0)
    assert nodes==expected_roots
    assert all(ev([j*L[j] for j in range(1,8)],x) for x in nodes)
    def inv(x): return pow(x%mod,-1,mod)
    product=1
    count=0
    for Q in combinations(nodes,3):
        P=reduce(lambda a,r:mul(a,[-r,1]),Q,[0,1])
        for z in Q:
            if mode=='standard':
                J=[ev([0]*(j+1)+[c*inv(j+k+1)%mod for k,c in enumerate(P)],z)
                   for j in range(3)]
            else:
                scaled=reduce(lambda a,r:mul(a,[-r,z]),Q,[0,z])
                J=[pow(z,j+1,mod)*sum(c*inv(k+j+1) for k,c in enumerate(scaled))%mod
                   for j in range(3)]
            D=(J[0]*J[2]-J[1]**2)%mod
            assert D
            product=product*D%mod
            count+=1
    assert count==105 and product==expected_prod
    print(f'{mod}: all {count} marked Gauss roles nonzero, product {product}.')
