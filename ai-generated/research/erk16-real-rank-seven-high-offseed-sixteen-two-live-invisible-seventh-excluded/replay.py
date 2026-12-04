# Exact quartic Lobatto tests for the two-copy upper capacity.
# Products: first moment guard, first and second individual stops, pooled stop.
from fractions import Fraction as F
from itertools import combinations, permutations

def run(p):
    P=[F(-1,1430),F(7,286),F(-7,26),F(35,26),F(-7,2),F(49,10),F(-7,2),F(1)]
    P=[f.numerator*pow(f.denominator,-1,p)%p for f in P]
    def ev(J,x):
        r=0
        for u in reversed(J): r=(r*x+u)%p
        return r
    rr=[x for x in range(p) if ev(P,x)==0]
    assert len(rr)==7 and 0 not in rr and 1 not in rr
    def poly(xs):
        c=[1]
        for x in xs:
            d=[0]*(len(c)+1)
            for i,a in enumerate(c): d[i]=(d[i]-x*a)%p;d[i+1]=(d[i+1]+a)%p
            c=d
        return c
    def I(P,a,k):
        return sum(b*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,b in enumerate(P))%p
    counts=[0]*4; prods=[1]*4
    for s in combinations(rr,4):
        J=poly(s)
        proper=[x for x in rr if x not in s]
        alive=[0,*proper,1]
        M={a:I(poly([*s,*[x for x in alive if x!=a]]),1,0) for a in proper}
        for a,b in permutations(proper,2):
            u,v,w=[I(J,a,k) for k in (1,2,3)]
            f,g,h=[I(J,b,k) for k in (1,2,3)]
            da=(v*v-u*w)%p
            db=((a*u+v)*g-a*v*f-u*h)%p
            vals=(u,da,db,(M[a]*da-M[b]*db)%p)
            for i,x in enumerate(vals):
                counts[i]+=1
                prods[i]=prods[i]*x%p
    expected={1033:[767,372,938,825], 100483:[7743,92543,4680,83721]}
    assert counts==[210]*4
    assert prods==expected[p] and all(prods)
    print(p,counts,prods)

for p in (1033,100483): run(p)
