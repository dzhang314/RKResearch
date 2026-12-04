"""Fixed field tests for the four effective honest clocks; no tableau unknowns."""
import sys
from pathlib import Path
from itertools import permutations
from math import prod
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
 "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev

def det(z):
    if len(z)==1:return z[0][0]
    return sum(((-1)**i*a*det([r[:i]+r[i+1:] for r in z[1:]]) for i,a in enumerate(z[0])),K(0))
def primitives(p):
    D=monic([K(0),K(0),p,p]);out=[]
    for j in range(3):
        D=[K(0)]+[x/(k+1) for k,x in enumerate(D)]
        out.append([ev(D,x) for x in roots])
    return out

s=[1-x for x in roots];F=monic([K(0),*roots]);G=[J(F,x) for x in roots]
for p,t in permutations(range(5),2):
    I=[i for i in range(5) if i not in (p,t)];P,Q,_=primitives(roots[p])
    assert det([[f[i] for i in I] for f in (P,[x*y for x,y in zip(s,P)],Q)])
print('Three compulsory positive P sites: 20/20 nonzero determinants.')
for a,k in permutations(range(5),2):
    D=[i for i in range(5) if i!=a]
    d={i:1/prod((s[i]-s[j] for j in D if i!=j),start=K(1)) for i in D}
    for p in (a,k):
        P,Q,R=primitives(roots[p]);assert all(Q[i] for i in D)
        # Stage eleven honest: z_1=s_a is the stage-ten raw reflection.
        assert det([[f[i] for i in D] for f in (P,[s[i]*P[i] for i in range(5)],Q,
            [Q[i]/(s[i]-s[a]) if i!=a else K(0) for i in range(5)])])
        # Stage eleven raw: two columns for the one genuine grade-seven correction.
        def m(f,n):return sum(d[i]*s[i]**n*f[i]/Q[i] for i in D)
        assert m(R,0)*m(G,1)-m(R,1)*m(G,0)
    print('PASS earlier Q',a,'defective Q',k,'both physical 4/5 roles, both stage-eleven alternatives')
print('Stage eleven honest: 40/40; stage eleven raw: 40/40.')
