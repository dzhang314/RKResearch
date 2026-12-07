"""Fixed host spectrum: standalone exact finite-field gates."""
from itertools import combinations
from functools import reduce
from operator import mul
p=113
def d(x):
    a=0
    for k in (132,-330,300,-120,20,-1):
        a=(a*x+k)%p
    return a
roots=tuple(x for x in range(p) if d(1-x)==0)
assert roots==(7,21,57,93,107)
assert 132%p and 0 not in roots and 1 not in roots
roots=(1,)+roots
def stationary(R,x):
    a,b,c=R
    s1=a+b+c
    s2=a*b+a*c+b*c
    s3=a*b*c
    return (5*x**3-4*s1*x*x+3*s2*x-2*s3)%p
fixed=[stationary(R,x) for R in combinations(roots,3) for x in roots if x not in R]
double=[stationary(R,2*x) for R in combinations(roots,3) for x in R]
assert len(fixed)==len(double)==60
assert all(fixed) and all(double)
assert reduce(mul,fixed,1)%p==92
assert reduce(mul,double,1)%p==97
pairs=[(t,x) for t in roots for x in roots if t!=x and (2*t-x)%p==0]
assert pairs==[(57,1)]
print('mod 113 reflected roots 1,7,21,57,93,107; 60 fixed stationary tests product92; 60 doubled tests product97; sole fixed double pair 57,1.')
