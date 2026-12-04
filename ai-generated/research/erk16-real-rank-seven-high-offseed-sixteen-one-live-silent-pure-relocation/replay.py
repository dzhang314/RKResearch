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

    prod=1; bad=[];cnt=0
    for ss in combinations(rr,5):
        J=poly(ss)
        val=(I(J,1,0)-I(J,1,1))%p
        prod=prod*val%p
        cnt+=1
        if not val:bad.append(ss)
    assert cnt==21 and not bad
    assert prod=={1033:871,100483:41142}[p]
    print(p,cnt,prod)
for p in (1033,100483):run(p)
