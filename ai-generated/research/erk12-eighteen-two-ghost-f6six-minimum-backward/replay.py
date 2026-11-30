from itertools import combinations
from math import isqrt, prod

D = [-1,20,-120,300,-330,132]
R = {181:[52,81,91,101,130], 43:[2,9,22,35,42]}
for p,roots in R.items():
    assert all(p % i for i in range(2,isqrt(p)+1))
    assert D[-1]%p and roots==[x for x in range(p)
        if sum(a*pow(x,i,p) for i,a in enumerate(D))%p==0]
    assert all((i*pow(i,-1,p))%p==1 for i in range(1,8))

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return c

def inventory(p, seed, degrees):
    roots=R[p]
    out=[]
    for k in degrees:
        for rs in combinations(roots,k):
            coeff=seed
            for r in rs:
                coeff=mul(coeff,[-r,1],p)
            for x in roots:
                if x not in rs:
                    out.append(sum(a*pow(x,i+1,p)*pow(i+1,-1,p)
                                   for i,a in enumerate(coeff))%p)
    return out

for p,seeds,degs,count,product in [
        (181,[0,1],range(5),80,54),
        (181,[0,1,-1],range(3),55,177),
        (43,[0,1,-1],[3],20,32)]:
    xs=inventory(p,seeds,degs)
    assert len(xs)==count and all(xs) and prod(xs)%p==product
print("Passed all 80 fixed omitted-root primitives and 75 endpoint-masked primitives.")

