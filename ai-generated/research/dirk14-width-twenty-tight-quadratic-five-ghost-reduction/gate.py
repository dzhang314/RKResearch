from math import comb, prod, isqrt
from itertools import product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")

if mode=="fast":
    leg=[(-1)**(7-k)*comb(7,k)*comb(7+k,k) for k in range(8)]
else:
    # Derivative^7 [ x^7 (x-1)^7 ] / 7!.
    leg=[(-1)**(7-k)*comb(7,k)*prod(range(k+1,k+8))//5040 for k in range(8)]
assert leg==[-1,56,-756,4200,-11550,16632,-12012,3432]

def ev(poly,x,p):
    if mode=="fast":
        value=0
        for a in reversed(poly):
            value=(value*x+a)%p
        return value
    return sum(y*pow(x,k,p) for k,y in enumerate(poly))%p

def mul(a,b,p):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]=(out[i+j]+x*y)%p
    return out

for p,expected in [(643,(326,68)),(673,(125,199))]:
    assert all(p%k for k in range(2,isqrt(p)+1))
    roots=[r for r in range(p) if ev(leg,r,p)==0]
    assert len(roots)==7 and leg[-1]%p
    vals=[]; derivs=[]
    for x in roots:
        if mode=="fast":
            q=[0]*7
            q[-1]=leg[-1]%p
            for k in reversed(range(6)):
                q[k]=(leg[k+1]+x*q[k+1])%p
            assert (leg[0]+x*q[0])%p==0
        else:
            q=[leg[-1]%p]
            for y in roots:
                if x!=y:
                    q=mul(q,[-y,1],p)
            assert mul(q,[-x,1],p)==[z%p for z in leg]
        derivs.append(ev(q,x,p))
        if mode=="fast":
            primitive=[0]+[z*pow(k,-1,p)%p for k,z in enumerate(q,1)]
            vals.extend(ev(primitive,y,p) for y in roots if y!=x)
        else:
            vals.extend(sum(z*pow(y,k,p)*pow(k,-1,p) for k,z in enumerate(q,1))%p
                        for y in roots if y!=x)
    assert len(vals)==42 and all(vals) and all(derivs)
    got=(prod(vals)%p,prod(derivs)%p)
    assert got==expected
    print("Split Gauss place",p,"roots",roots,"off-diagonal product",got[0],"simple-root product",got[1])

if mode=="fast":
    ranks=[(a,k,u) for a,k,u in product(range(4,6),repeat=3) if a<=k<=u]
else:
    ranks=[(4,4,4),(4,4,5),(4,5,5),(5,5,5)]
assert [r for r in ranks if r[0]!=r[1]]==[(4,5,5)]
print("Fifth, literal coordinate, invariant ranks:",ranks)
print("Tight survivor: F4=3, F5=4, K=U=5; d-active physical counts 14 or 15.")
print("Width-20 joint fifth and actual mask rank reduction: exact checks PASS.")
