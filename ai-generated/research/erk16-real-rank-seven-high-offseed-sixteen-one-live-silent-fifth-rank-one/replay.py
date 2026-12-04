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

    cnt=[0]*5; products=[1]*5; bad=[[] for _ in cnt]
    for d in range(5):
        for zero in (0,1):
            if d<zero:continue
            for ss in combinations(rr,d-zero):
                J=[*ss,*([0] if zero else [])]
                complement=[x for x in rr if x not in ss]
                for a,xi in permutations(complement,2):
                    test=I(poly([*J,xi]),a,1)
                    cnt[d]+=1;products[d]=products[d]*test%p
                    if not test:bad[d].append((J,a,xi))
    assert cnt==[42,252,630,840,630] and not any(bad)
    assert products==[74100,24365,99302,76893,5721]
    print(p,cnt,products)
run(100483)
